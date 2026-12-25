/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Markets.DeFi.LPContract
public import MathFinLib.Markets.DeFi.UniswapMechanics
public import MathFinLib.Models.BlackScholes.BlackScholesSDE
public import MathFinLib.Pricing.ContinuousSelfFinancing
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Loss-versus-rebalancing for a pool with a smooth value function

A liquidity pool whose value is a concave function `V(P)` of the price `P` of the risky asset loses
against a trader who holds the same quantity of the asset at every date and trades at the market
price. The loss is driven by the volatility of the price and by the curvature of `V`: Lemma 2 and
eq. (8) of Milionis, Moallemi, Roughgarden and Zhang (2022).

The trader follows the rebalancing strategy of the source (`IsRebalancingValue`): start with the
value `V(P₀)` of the pool, hold `x*(P_t) = V'(P_t)` units of the risky asset, which is what the pool
holds, and keep the rest in cash. The strategy is self-financing in the sense of
`IsSelfFinancingPortfolio`, so its value `R` moves by `dR = V'(P) dP`. For a positive price with an
Itô differential `dP = a dt + ∑ⱼ ηⱼ dBʲ` and `V` of class `C²` on `(0, ∞)`, Itô's formula for `V(P)`
gives, almost surely at every `t ≤ T` at once,

  `R_t = V(P_t) − ½ ∫₀ᵗ V''(P_s) ∑ⱼ ηⱼ² ds`,

and there is a rebalancing strategy with this value (`isRebalancingValue_iff`,
`exists_isRebalancingValue`). When the volatility of the price is `σ`, `∑ⱼ ηⱼ² = σ² P²` and

  `R_t − V(P_t) = −½ ∫₀ᵗ σ_s² P_s² V''(P_s) ds`

is the loss-versus-rebalancing process of the source, eq. (6) with Lemma 2. It does not depend on
the drift of the price, and `σ` may be stochastic. The loss is not negative when `V` is concave.

For the constant-product pool, `V(P) = 2L√P` (Example 3, eq. (19)), it is `⅛ ∫₀ᵗ σ_s² V(P_s) ds`:
the pool loses `σ²/8` of its value per unit time. The value `2L√P` is concave for `L ≥ 0`, so the
loss is not negative. For a geometric Brownian price, the setting of the source, the rebalancing
strategy exists and the formula holds with a constant `σ`
(`exists_isRebalancingValue_geometricBrownian`).

## Relation to impermanent loss

The library's `impermanentLoss` (`Markets/DeFi/UniswapMechanics.lean`) compares the pool with the
strategy that never trades and keeps the initial reserves, the "loss-versus-holding" of the source.
It is a signed relative return and is never positive (`impermanentLoss_nonpos`). The source relates
the two losses: its §5.2 Corollary 1 is the decomposition
`LVH_t = LVR_t + ∫₀ᵗ [x*(P₀) − x*(P_s)] dP_s`, and its §8 shows that the loss-versus-holding is not
cumulative over subintervals. No identity between the two is proved here.

## Main definitions

* `IsRebalancingValue`: the value of the rebalancing strategy of a pool.
* `cpPoolValue`: the value `2L√P` of the constant-product pool (the same curve as the library's
  `constantProductPayoff`, by `cpPoolValue_eq_lpPortfolioValue`).
* `cpPoolHedge`: the holding of the risky asset, `V'(P) = L/√P`.
* `cpPoolCurvature`: the second derivative of the value, `−L/(2·P·√P)`.

## Main results

* `isRebalancingValue_iff`: the value of the rebalancing strategy is the value of the pool less half
  the integral of `V''(P)` against the quadratic variation of the price.
* `exists_isRebalancingValue`: there is a rebalancing strategy.
* `IsRebalancingValue.sub_poolValue_eq`: the loss-versus-rebalancing at the volatility `σ`.
* `IsRebalancingValue.poolValue_le`: the loss is not negative for a concave value function.
* `IsRebalancingValue.sub_cpPoolValue_eq`: the constant-product pool loses `σ²/8` of its value per
  unit time.
* `concaveOn_cpPoolValue`: the value of the constant-product pool is concave in the price.
* `exists_isRebalancingValue_geometricBrownian`: the loss of the constant-product pool for a
  geometric Brownian price.
* `cpPoolValue_eq_lpPortfolioValue`, `cpPoolHedge_eq_reservesX`: the value and the holding of the
  constant-product pool are the library's static reserves (`lpPortfolioValue_eq`,
  `impermanentLossReservesX`), at the deposit-price normalization.

## References

* [J. Milionis, C. C. Moallemi, T. Roughgarden and A. L. Zhang, *Automated market making and
  loss-versus-rebalancing*][MilionisMoallemiRoughgardenZhang2022], §4 (Lemma 1, Lemma 2,
  eq. (8)), Example 3 (eq. (19)), §8. The numbering follows arXiv v6 (2026-08-20); the 2022
  versions number this material differently (the loss characterization is Theorem 1 there).

## Tags

loss-versus-rebalancing, LVR, automated market maker, constant product, liquidity provider,
impermanent loss, Itô correction, MSC 91G80, JEL G23
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ContinuousMarket (IsSelfFinancingPortfolio
  isSelfFinancingPortfolio_pair_residual_iff)
open MathFinLib.Contracts.BlackScholes (pathAssets hasItoDifferential_pathAssets
  isStronglyPredictable_pathAssets)
open MathFinLib.FilteredIto.CommonNoise (IsBrownianFamily)
open MathFinLib.FilteredIto.CommonPredictable (timeMeasureT)
open MathFinLib.ItoIntegralL2 (timeMeasure)
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal

namespace MathFinLib.DeFi

section Rebalancing

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
  {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {V : ℝ → ℝ} {P R a σ : ℝ≥0 → Ω → ℝ}
  {η : J → ℝ≥0 → Ω → ℝ}

/-- **The rebalancing strategy** of a pool with value function `V` along the price `P` (eq. (5) of
the source): `R` is the value of the self-financing strategy that starts with the value `V(P₀)` of
the pool, holds `V'(P)` units of the risky asset, and keeps the rest, `R − V'(P) P`, in cash that
earns no interest. -/
structure IsRebalancingValue (hB : IsBrownianFamily B ℱ μ) (T : ℝ≥0) (V : ℝ → ℝ)
    (P R : ℝ≥0 → Ω → ℝ) : Prop where
  initial : ∀ᵐ ω ∂μ, R 0 ω = V (P 0 ω)
  selfFinancing : IsSelfFinancingPortfolio hB T
    (fun k : Option Unit ↦ k.elim (fun _ _ ↦ 1) fun _ ↦ P)
    fun k ↦ k.elim (fun t ω ↦ R t ω - deriv V (P t ω) * P t ω) fun _ t ω ↦ deriv V (P t ω)

variable (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hP : HasItoDifferential hB T P a η)
include hBc hP

/-- A process is the value of the rebalancing strategy if and only if it starts at `V(P₀)`, the
holdings are predictable, and it moves by `dR = V'(P) dP`. -/
theorem isRebalancingValue_iff_hasItoDifferential :
    IsRebalancingValue hB T V P R ↔ (∀ᵐ ω ∂μ, R 0 ω = V (P 0 ω)) ∧
      (IsStronglyPredictable ℱ (fun t ω ↦ R t ω - deriv V (P t ω) * P t ω) ∧
        IsStronglyPredictable ℱ fun t ω ↦ deriv V (P t ω)) ∧
      HasItoDifferential hB T R (fun s ω ↦ deriv V (P s ω) * a s ω)
        fun j s ω ↦ deriv V (P s ω) * η j s ω := by
  have h := isSelfFinancingPortfolio_pair_residual_iff (N := fun _ _ ↦ 1) (ρ := fun _ _ ↦ 0)
    (X := R) (φ := fun t ω ↦ deriv V (P t ω)) hBc
    (by simpa only [zero_mul] using HasItoDifferential.const hB hBc T 1) (fun _ _ ↦ one_ne_zero) hP
  simp only [div_one, zero_mul, add_zero] at h
  exact ⟨fun hR ↦ ⟨hR.initial, h.mp hR.selfFinancing⟩, fun hR ↦ ⟨hR.1, h.mpr hR.2⟩⟩

/-- The value of the rebalancing strategy moves by `dR = V'(P) dP`. -/
theorem IsRebalancingValue.hasItoDifferential (h : IsRebalancingValue hB T V P R) :
    HasItoDifferential hB T R (fun s ω ↦ deriv V (P s ω) * a s ω)
      fun j s ω ↦ deriv V (P s ω) * η j s ω :=
  ((isRebalancingValue_iff_hasItoDifferential hBc hP).mp h).2.2

variable (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < P t ω)
  (hV : ContDiffOn ℝ 2 V (Ioi 0))
include h0 hpos hV

/-- The value of the pool, less the correction of Itô's formula, moves by `V'(P) dP`. -/
theorem hasItoDifferential_poolValue_sub :
    HasItoDifferential hB T (fun t ω ↦ V (P t ω)
        - 1 / 2 * ∫ s in Ioc 0 t, deriv (deriv V) (P s ω) * ∑ j, η j s ω ^ 2 ∂timeMeasure)
      (fun s ω ↦ deriv V (P s ω) * a s ω) fun j s ω ↦ deriv V (P s ω) * η j s ω := by
  let c (s : ℝ≥0) (ω : Ω) : ℝ := 1 / 2 * (deriv (deriv V) (P s ω) * ∑ j, η j s ω ^ 2)
  have hVP : HasItoDifferential hB T (fun t ω ↦ V (P t ω))
      (fun s ω ↦ deriv V (P s ω) * a s ω + c s ω) fun j s ω ↦ deriv V (P s ω) * η j s ω := by
    simpa only [c, sq] using hP.comp_scalar hBc h0 isOpen_Ioi hV hpos
  -- the correction is a drift, because `V''` is bounded along the path
  have hc : PredictableMemLp ℱ μ T 1 c := by
    have h1 : PredictableMemLp ℱ μ T ∞ fun s ω ↦ deriv (deriv V) (P s ω) :=
      PredictableMemLp.of_continuousOn_comp h0 (X := fun _ : Unit ↦ P)
        (g := fun p ↦ deriv (deriv V) (p.2 ())) (U := {p | 0 < p.2 ()})
        (fun _ ↦ hP.exists_version hBc h0) (measurableSet_lt measurable_const (by fun_prop))
        (((hV.deriv_of_isOpen isOpen_Ioi one_add_one_eq_two.le).continuousOn_deriv_of_isOpen
          isOpen_Ioi le_rfl).comp (Continuous.continuousOn (by fun_prop)) fun _ h ↦ h) hpos
    have h2 : PredictableMemLp ℱ μ T 1 fun s ω ↦ ∑ j, η j s ω * η j s ω :=
      PredictableMemLp.sum Finset.univ fun j ↦ (hP.noise j).mul (hP.noise j)
    simpa only [c, sq] using (h1.mul h2).const_mul (1 / 2)
  exact (hVP.sub (HasItoDifferential.of_driftPath hB hBc (x := fun _ ↦ 0) measurable_const hc
    (ae_of_all _ fun _ _ _ ↦ (zero_add _).symm)) hBc).congr
    (ae_of_all _ fun ω t _ ↦ congrArg (V (P t ω) - ·) (integral_const_mul _ _))
    (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ add_sub_cancel_right _ _)
    fun _ ↦ ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ sub_zero _

/-- The value of a rebalancing strategy is `R_t = V(P_t) − ½ ∫₀ᵗ V''(P_s) ∑ⱼ ηⱼ² ds`, almost surely
at every `t ≤ T` at once. -/
theorem IsRebalancingValue.eq_poolValue_sub (h : IsRebalancingValue hB T V P R) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, R t ω = V (P t ω)
      - 1 / 2 * ∫ s in Ioc 0 t, deriv (deriv V) (P s ω) * ∑ j, η j s ω ^ 2 ∂timeMeasure := by
  filter_upwards [(h.hasItoDifferential hBc hP).ae_forall_sub_eq hBc
    (hasItoDifferential_poolValue_sub hBc hP h0 hpos hV), h.initial] with ω h1 h2 t ht
  have h3 := h1 t ht
  rw [h2, Ioc_self, setIntegral_empty, mul_zero, sub_zero, sub_self] at h3
  exact sub_eq_zero.mp h3

/-- **The value of the rebalancing strategy** (eq. (31) of the source against eq. (5)). For a
positive price with `dP = a dt + ∑ⱼ ηⱼ dBʲ` and a value function of class `C²` on `(0, ∞)`, a
predictable process `R` is the value of the rebalancing strategy if and only if, almost surely at
every `t ≤ T` at once, `R_t = V(P_t) − ½ ∫₀ᵗ V''(P_s) ∑ⱼ ηⱼ² ds`. So the value is unique;
`exists_isRebalancingValue` is the existence. -/
theorem isRebalancingValue_iff (hPp : IsStronglyPredictable ℱ P) (hRp : IsStronglyPredictable ℱ R) :
    IsRebalancingValue hB T V P R ↔ ∀ᵐ ω ∂μ, ∀ t ≤ T, R t ω = V (P t ω)
      - 1 / 2 * ∫ s in Ioc 0 t, deriv (deriv V) (P s ω) * ∑ j, η j s ω ^ 2 ∂timeMeasure := by
  refine ⟨fun h ↦ h.eq_poolValue_sub hBc hP h0 hpos hV, fun h ↦ ?_⟩
  have hφ : IsStronglyPredictable ℱ fun t ω ↦ deriv V (P t ω) :=
    FilteredIto.IsStronglyPredictable.comp_time hPp (f := fun _ x ↦ deriv V x)
      ((measurable_deriv V).comp measurable_snd)
  refine (isRebalancingValue_iff_hasItoDifferential hBc hP).mpr
    ⟨h.mono fun ω h1 ↦ ?_, ⟨hRp.sub (hφ.mul hPp), hφ⟩,
      (hasItoDifferential_poolValue_sub hBc hP h0 hpos hV).congr
        (h.mono fun ω h1 t ht ↦ (h1 t ht).symm) (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl)
        fun _ ↦ ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ rfl⟩
  rw [h1 0 zero_le, Ioc_self, setIntegral_empty, mul_zero, sub_zero]

/-- **There is a rebalancing strategy**, for a positive price with an Itô differential and a value
function of class `C²` on `(0, ∞)`. -/
theorem exists_isRebalancingValue (hPp : IsStronglyPredictable ℱ P) :
    ∃ R, IsRebalancingValue hB T V P R := by
  obtain ⟨R, hRa, hRc, hR⟩ :=
    (hasItoDifferential_poolValue_sub hBc hP h0 hpos hV).exists_version hBc h0
  exact ⟨R, (isRebalancingValue_iff hBc hP h0 hpos hV hPp
    (hRa.isStronglyPredictable_of_leftContinuous fun ω _ ↦ (hRc ω).continuousWithinAt)).mpr hR⟩

/-- **The loss is not negative** (Lemma 2 of the source): when the value function is concave, the
pool is never ahead of the rebalancing strategy. -/
theorem IsRebalancingValue.poolValue_le (h : IsRebalancingValue hB T V P R)
    (hconc : ConcaveOn ℝ (Ioi 0) V) : ∀ᵐ ω ∂μ, ∀ t ≤ T, V (P t ω) ≤ R t ω := by
  have hV2 {p : ℝ} (hp : 0 < p) : deriv (deriv V) p ≤ 0 := by
    have hd (x : ℝ) (hx : x ∈ Ioi 0) : DifferentiableAt ℝ V x :=
      (hV.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt two_ne_zero
    rw [← derivWithin_of_isOpen isOpen_Ioi (mem_Ioi.2 hp)]
    exact (hconc.antitoneOn_deriv hd).derivWithin_nonpos
  filter_upwards [h.eq_poolValue_sub hBc hP h0 hpos hV, hpos] with ω h1 h2 t ht
  rw [h1 t ht, le_sub_self_iff]
  exact mul_nonpos_of_nonneg_of_nonpos one_half_pos.le
    (setIntegral_nonpos measurableSet_Ioc fun s hs ↦ mul_nonpos_of_nonpos_of_nonneg
      (hV2 (h2 s (hs.2.trans ht))) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- **Loss-versus-rebalancing** (eq. (6) of the source with Lemma 2). For a price with volatility
`σ` the rebalancing strategy is ahead of the pool by the integral of the rate
`ℓ(σ, P) = −½ σ² P² V''(P)`, almost surely at every `t ≤ T` at once. The identity is signed. -/
theorem IsRebalancingValue.sub_poolValue_eq (h : IsRebalancingValue hB T V P R)
    (hvol : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω ^ 2 = (σ s ω * P s ω) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, R t ω - V (P t ω)
      = ∫ s in Ioc 0 t, -(1 / 2) * (σ s ω * P s ω) ^ 2 * deriv (deriv V) (P s ω) ∂timeMeasure := by
  filter_upwards [h.eq_poolValue_sub hBc hP h0 hpos hV, hvol] with ω h1 h2 t ht
  rw [h1 t ht, sub_sub_cancel_left, ← integral_const_mul, ← integral_neg]
  refine integral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht)
    h2).mono fun s h3 ↦ ?_)
  simp only [h3]
  ring

end Rebalancing

/-! ### The constant-product pool -/

/-- The value of the constant-product pool at the price `P` (Example 3, eq. (19) of the source):
`2L√P`, with `L ≥ 0` the liquidity of the pool. It is meant for `P > 0`. -/
noncomputable def cpPoolValue (L : ℝ) : ℝ → ℝ := fun p ↦ 2 * L * Real.sqrt p

/-- The holding of the risky asset in the constant-product pool, `x*(P) = V'(P) = L/√P`: for `L ≥ 0`
the reserve of the pool at the price `P > 0` (the source's Lemma 1, part 2). -/
noncomputable def cpPoolHedge (L : ℝ) : ℝ → ℝ := fun p ↦ L / Real.sqrt p

/-- The curvature of the value of the constant-product pool, `V''(P) = −L/(2·P·√P)` for `P > 0`
(the source's Lemma 1, part 3). -/
noncomputable def cpPoolCurvature (L : ℝ) : ℝ → ℝ := fun p ↦ -(L / (2 * (p * Real.sqrt p)))

/-- The holding is the derivative of the value of the pool. -/
theorem hasDerivAt_cpPoolValue (L p : ℝ) (hp : 0 < p) :
    HasDerivAt (cpPoolValue L) (cpPoolHedge L p) p := by
  have h0 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt p)) p := Real.hasDerivAt_sqrt hp.ne'
  have h1 : HasDerivAt (fun q : ℝ ↦ (2 * L) * Real.sqrt q)
      ((2 * L) * (1 / (2 * Real.sqrt p))) p := HasDerivAt.const_mul (2 * L) h0
  rw [show ((2 * L) * (1 / (2 * Real.sqrt p)) : ℝ) = cpPoolHedge L p by
    unfold cpPoolHedge
    field_simp] at h1
  exact h1

/-- The curvature is the derivative of the holding. -/
theorem hasDerivAt_cpPoolHedge (L p : ℝ) (hp : 0 < p) :
    HasDerivAt (cpPoolHedge L) (cpPoolCurvature L p) p := by
  have hs : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp.le
  have h0 : HasDerivAt (fun q : ℝ ↦ (L : ℝ) / Real.sqrt q)
      ((0 * Real.sqrt p - L * (1 / (2 * Real.sqrt p))) / Real.sqrt p ^ 2) p :=
    HasDerivAt.div (hasDerivAt_const (c := L) p) (Real.hasDerivAt_sqrt hp.ne')
      ((Real.sqrt_ne_zero').mpr hp)
  rw [hs] at h0
  rw [show ((0 * Real.sqrt p - L * (1 / (2 * Real.sqrt p))) / p : ℝ)
      = cpPoolCurvature L p by
    unfold cpPoolCurvature
    field_simp
    ring] at h0
  exact h0

/-- The value of the constant-product pool is smooth on `(0, ∞)`. -/
theorem contDiffOn_cpPoolValue (L : ℝ) : ContDiffOn ℝ 2 (cpPoolValue L) (Ioi 0) :=
  contDiffOn_const.mul (contDiffOn_id.sqrt fun _ hp ↦ (mem_Ioi.1 hp).ne')

/-- The value of a constant-product pool with liquidity `L ≥ 0` is a concave function of the price
(the source's Lemma 1, part 3). -/
theorem concaveOn_cpPoolValue {L : ℝ} (hL : 0 ≤ L) : ConcaveOn ℝ (Ioi 0) (cpPoolValue L) :=
  (Real.strictConcaveOn_sqrt.concaveOn.subset Ioi_subset_Ici_self (convex_Ioi 0)).smul
    (mul_nonneg zero_le_two hL)

/-- The second derivative of the value of the constant-product pool. -/
theorem deriv_deriv_cpPoolValue (L : ℝ) {p : ℝ} (hp : 0 < p) :
    deriv (deriv (cpPoolValue L)) p = cpPoolCurvature L p := by
  have h : deriv (cpPoolValue L) =ᶠ[nhds p] cpPoolHedge L := by
    filter_upwards [Ioi_mem_nhds hp] with q hq using (hasDerivAt_cpPoolValue L q hq).deriv
  rw [h.deriv_eq, (hasDerivAt_cpPoolHedge L p hp).deriv]

/-- The curvature against the square of the price: `P² V''(P) = −V(P)/4`. -/
theorem sq_mul_cpPoolCurvature (L : ℝ) {p : ℝ} (hp : 0 < p) :
    p ^ 2 * cpPoolCurvature L p = -(1 / 4) * cpPoolValue L p := by
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ s ^ 2 = p :=
    ⟨Real.sqrt p, Real.sqrt_pos.2 hp, Real.sq_sqrt hp.le⟩
  rw [cpPoolCurvature, cpPoolValue, Real.sqrt_sq hs.le]
  field_simp
  ring

/-- **The constant-product value function is the library's static LP portfolio value**: a
deposit `(x₀, y₀)` at the pool price `y₀/x₀` has liquidity `L = √(x₀·y₀)`, and marking it at
the absolute price `P` (the price factor `P·x₀/y₀` from the deposit price) is worth exactly
`cpPoolValue L P`: the same curve `lpPortfolioValue_eq` gives, proved through the library's
`eval_constantProductPayoff`. -/
theorem cpPoolValue_eq_lpPortfolioValue (x0 y0 P : ℝ) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (hP : 0 < P) :
    cpPoolValue (Real.sqrt (x0 * y0)) P
      = impermanentLossReservesX x0 y0 (P * x0 / y0)
          * ((P * x0 / y0) * y0 / x0)
        + impermanentLossReservesY x0 y0 (P * x0 / y0) := by
  rw [show (P * x0 / y0) * y0 / x0 = P from by field_simp]
  have h := eval_constantProductPayoff hx0 hy0 (0 : ℝ≥0) (fun _ _ ↦ P) hP
  simp only [constantProductPayoff, Contracts.Payoff.eval, eval_sqrtObs] at h
  change 2 * Real.sqrt (x0 * y0) * Real.sqrt P = _
  exact h

/-- **The constant-product hedge holding is the pool's X reserve**: at the absolute price `P`,
the deposit `(x₀, y₀)` at the pool price holds `x*(P) = L/√P` with `L = √(x₀·y₀)`, exactly the
rebalanced reserve `impermanentLossReservesX x0 y0 (P·x₀/y₀)` — the same curve, proved equal. -/
theorem cpPoolHedge_eq_reservesX (x0 y0 P : ℝ) (hx0 : 0 < x0) (hy0 : 0 < y0)
    (hP : 0 < P) :
    cpPoolHedge (Real.sqrt (x0 * y0)) P = impermanentLossReservesX x0 y0 (P * x0 / y0) := by
  rw [cpPoolHedge, impermanentLossReservesX,
    ← Real.sqrt_div (by positivity : (0 : ℝ) ≤ x0 * y0)]
  congr 1
  field_simp [hx0.ne', hy0.ne', hP.ne']

/-- **The loss of the constant-product pool** (Lemma 2 at Example 3, eq. (19) of the source):
against the rebalancing strategy the pool loses `σ²/8` of its value per unit time,
`R_t − V(P_t) = ⅛ ∫₀ᵗ σ_s² V(P_s) ds`, almost surely at every `t ≤ T` at once. The volatility `σ` of
the price may be stochastic, and its drift plays no part. The identity holds for `L` of any sign. -/
theorem IsRebalancingValue.sub_cpPoolValue_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {J : Type*} [Fintype J] {B : J → ℝ≥0 → Ω → ℝ}
    {hB : IsBrownianFamily B ℱ μ} {T : ℝ≥0} {P R a σ : ℝ≥0 → Ω → ℝ} {η : J → ℝ≥0 → Ω → ℝ} {L : ℝ}
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hP : HasItoDifferential hB T P a η)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < P t ω)
    (h : IsRebalancingValue hB T (cpPoolValue L) P R)
    (hvol : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasureT T, ∑ j, η j s ω ^ 2 = (σ s ω * P s ω) ^ 2) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, R t ω - cpPoolValue L (P t ω)
      = 1 / 8 * ∫ s in Ioc 0 t, σ s ω ^ 2 * cpPoolValue L (P s ω) ∂timeMeasure := by
  filter_upwards [h.sub_poolValue_eq hBc hP h0 hpos (contDiffOn_cpPoolValue L) hvol, hpos]
    with ω h1 h2 t ht
  rw [h1 t ht, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
  have hp := h2 s (hs.2.trans ht)
  rw [deriv_deriv_cpPoolValue L hp]
  linear_combination -(1 / 2) * σ s ω ^ 2 * sq_mul_cpPoolCurvature L hp

/-- **The loss of the constant-product pool for a geometric Brownian price** (eq. (19) of the
source). Let `P_t = S₀ exp((m − σ²/2)t + σB_t)` with `S₀ > 0`, and let the liquidity be `L ≥ 0`.
There is a rebalancing strategy, and its value `R` satisfies
`0 ≤ R_t − V(P_t) = (σ²/8) ∫₀ᵗ V(P_s) ds`, almost surely at every `t ≤ T` at once. Every other
rebalancing strategy has the same value, by `IsRebalancingValue.eq_poolValue_sub`. -/
theorem exists_isRebalancingValue_geometricBrownian {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsFilteredPreBrownian B ℱ μ) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (h0 : nullsAlg mΩ μ ≤ ℱ 0) (T : ℝ≥0) {S₀ L : ℝ} (hS₀ : 0 < S₀) (hL : 0 ≤ L) (m σ : ℝ) :
    ∃ R, IsRebalancingValue (.singleton hB) T (cpPoolValue L) (pathAssets S₀ m σ B ()) R ∧
      ∀ᵐ ω ∂μ, ∀ t ≤ T, cpPoolValue L (pathAssets S₀ m σ B () t ω) ≤ R t ω ∧
        R t ω - cpPoolValue L (pathAssets S₀ m σ B () t ω) = σ ^ 2 / 8
          * ∫ s in Ioc 0 t, cpPoolValue L (pathAssets S₀ m σ B () s ω) ∂timeMeasure := by
  have hP := hasItoDifferential_pathAssets hB hBc T S₀ m σ
  have hpos : ∀ᵐ ω ∂μ, ∀ t ≤ T, 0 < pathAssets S₀ m σ B () t ω :=
    ae_of_all _ fun _ _ _ ↦ mul_pos hS₀ (Real.exp_pos _)
  obtain ⟨R, hR⟩ := exists_isRebalancingValue (fun _ ↦ hBc) hP h0 hpos (contDiffOn_cpPoolValue L)
    (isStronglyPredictable_pathAssets hB.stronglyAdapted hBc S₀ m σ)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hR.poolValue_le (fun _ ↦ hBc) hP h0 hpos (contDiffOn_cpPoolValue L)
      (concaveOn_cpPoolValue hL),
    hR.sub_cpPoolValue_eq (σ := fun _ _ ↦ σ) (fun _ ↦ hBc) hP h0 hpos
      (ae_of_all _ fun _ ↦ ae_of_all _ fun _ ↦ Fintype.sum_unique _)] with ω h1 h2 t ht
  refine ⟨h1 t ht, (h2 t ht).trans ?_⟩
  rw [integral_const_mul]
  ring

end MathFinLib.DeFi
