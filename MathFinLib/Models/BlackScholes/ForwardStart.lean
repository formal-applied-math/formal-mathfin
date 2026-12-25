/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Models.BlackScholes.Forward
public import MathFinLib.Models.BlackScholes.Market
public import MathFinLib.Models.BlackScholes.PDE
public import MathFinLib.Probability.Analysis.IndepFreezing

/-!
# The forward-start call in the Black–Scholes market

A forward-start call sets its strike at a future reset date `t₁` as a fixed multiple `α` of the
asset price then observed, and pays `max (S_T − α S_{t₁}) 0` at the maturity `T`
(`forwardStartCall`). Under the risk-neutral
dynamics the ratio `S_T / S_{t₁}` is a function of the Brownian increment `B_T − B_{t₁}`, which is
independent of everything known at `t₁`, so the price factorizes (`condExp_mul_of_indep`): the
discounted price at `t₁` freezes at its mean, and the payoff of the ratio keeps the law of a
unit-spot asset over the remaining time `τ = T − t₁`. The frozen leg contributes the martingale
mean `e^{−rt₁} 𝔼[S_{t₁}] = S₀` (`discounted_terminal_eq_S0`), the ratio leg the Black–Scholes call
price on a unit spot, `bsCallFormula α r σ 1 τ` (`integral_bsCall_payoff_eq_bsCallFormula`). The
closed form
`S₀ · bsCallFormula α r σ 1 (T − t₁)` is Rubinstein's at zero dividend yield; with a continuous
dividend
yield `q` the asset drifts at `r − q` and the value is `S₀ e^{−qT} · bsCallFormula α (r − q) σ 1 (T
− t₁)`
(`value_forwardStartCall_div`), the discount `e^{−rT}` splitting as `e^{−qT} e^{−(r−q)T}`.

## Main results

* `value_forwardStartCall`: on the risk-neutral geometric Brownian path of a filtered
  pre-Brownian motion, the forward-start call's value is `S₀ · bsCallFormula α r σ 1 (T − t₁)`.
* `value_forwardStartCall_div`: the same with a continuous dividend yield `q`: the asset is
  `pathAssets S₀ (r − q) σ B` and the value is `S₀ e^{−qT} · bsCallFormula α (r − q) σ 1 (T − t₁)`
  (equal to `S₀ e^{−qt₁} · bsDivCallFormula α r q σ 1 (T − t₁)`), Rubinstein's general formula;
  at `q = 0` it is `value_forwardStartCall`.
* `price_forwardStartCall_constGirsanovMeasure`: in the Black–Scholes market, under the Girsanov
  pricing measure of the market price of risk, the forward-start call has that same price,
  whatever the physical drift.

## References

* [M. Rubinstein, *Pay now, choose later*][Rubinstein1991PayNow], *Risk* 4(2), February 1991,
  pp. 44–47
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 26 §5
* [QuantLib, `ql/pricingengines/forward/forwardengine.hpp`][QuantLibForwardEngine] (the reference
  implementation; at zero dividend yield it reaches the closed form above)
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII],
  3.3.2; 3.3.4

## Tags

forward-start option, delayed strike, Black–Scholes market, independent increments, geometric
Brownian motion, MSC 91G20, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal ENNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- **The forward-start call's Black–Scholes value.** For a filtered pre-Brownian motion `B`
under a probability measure `Q`, the value of `forwardStartCall α t₁ T` on the risk-neutral asset
`pathAssets S₀ r σ B` at the discount `e^{−rT}` is `S₀ · bsCallFormula α r σ 1 (T − t₁)`: the payoff
factorizes as the price at `t₁` against the ratio `S_T/S_{t₁}`, the increment `B_T − B_{t₁}` is
independent of `𝓕 t₁` (so the expectation of the product splits, `condExp_mul_of_indep`), the
frozen leg has mean `e^{−rt₁}𝔼[S_{t₁}] = S₀` (`discounted_terminal_eq_S0`), and the ratio leg is
`bsCallFormula` on a unit spot (`integral_bsCall_payoff_eq_bsCallFormula`). Rubinstein's formula at
zero dividend
yield; the general formula's dividend scaling `S₀ e^{−qT}` and rate `r − q` are absent because
this asset pays no dividends. The case `t₁ = 0` is the vanilla call by degree-one homogeneity;
the hypothesis `0 < t₁` excludes it for the proof route (the `√t₁` standardization), not because
the identity fails there. -/
theorem value_forwardStartCall {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 Q)
    {S_0 r α σ : ℝ} {t₁ T : ℝ≥0} (hS₀ : 0 < S_0) (hα : 0 < α) (hσ : 0 < σ)
    (ht₁ : 0 < (t₁ : ℝ)) (hτ : (t₁ : ℝ) < (T : ℝ)) :
    (forwardStartCall α t₁ T).value Q (fun _ _ ↦ Real.exp (-(r * (T : ℝ))))
        (pathAssets S_0 r σ B)
      = S_0 * bsCallFormula α r σ 1 ((T : ℝ) - (t₁ : ℝ)) := by
  have hT : 0 < (T : ℝ) := lt_trans ht₁ hτ
  have ht₁T : t₁ ≤ T := by exact_mod_cast hτ.le
  have hposT := pathAssets_nonneg B hS₀.le r σ T
  have hpos₁ := pathAssets_nonneg B hS₀.le r σ t₁
  have hZlaw : HasLaw (fun ω ↦ (B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ)))
      (gaussianReal 0 1) Q :=
    scaled_increment_law hB.toIsPreBrownianReal (by exact_mod_cast hτ)
  have hZ₁ : BSCallHyp Q S_0 1 r σ (t₁ : ℝ) (fun ω ↦ B t₁ ω / Real.sqrt (t₁ : ℝ)) := by
    simpa using BSCallHyp.of_isPreBrownian Q B hB.toIsPreBrownianReal hS₀ one_pos hσ ht₁
  have hZT : BSCallHyp Q S_0 1 r σ (T : ℝ) (fun ω ↦ B T ω / Real.sqrt (T : ℝ)) := by
    simpa using BSCallHyp.of_isPreBrownian Q B hB.toIsPreBrownianReal hS₀ one_pos hσ hT
  have hZ₂ : BSCallHyp Q 1 α r σ ((T : ℝ) - (t₁ : ℝ))
      (fun ω ↦ (B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) :=
    ⟨⟨one_pos, hσ, sub_pos.2 hτ, hZlaw⟩, hα⟩
  have hint₁ : Integrable (fun ω ↦ pathAssets S_0 r σ B () t₁ ω) Q := by
    rw [funext fun ω ↦ pathAssets_eq_bsTerminal B ht₁ S_0 r σ ω]
    exact integrable_bsTerminal hZ₁.Z_law S_0 r σ (t₁ : ℝ)
  have hintT : Integrable (fun ω ↦ pathAssets S_0 r σ B () T ω) Q := by
    rw [funext fun ω ↦ pathAssets_eq_bsTerminal B hT S_0 r σ ω]
    exact integrable_bsTerminal hZT.Z_law S_0 r σ (T : ℝ)
  have hYi : Integrable
      (fun ω ↦ max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0) Q :=
    ((integrable_bsTerminal hZlaw 1 r σ ((T : ℝ) - (t₁ : ℝ))).sub'
      (integrable_const α)).pos_part
  have hXm : StronglyMeasurable[𝓕 t₁]
      (fun ω ↦ Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) := by
    simp only [pathAssets]
    have hm : Measurable[𝓕 t₁] (B t₁) :=
      StronglyMeasurable.measurable (hB.stronglyAdapted t₁)
    exact Measurable.stronglyMeasurable (Measurable.const_mul
      (Measurable.const_mul (Measurable.exp (Measurable.const_add
        (Measurable.const_mul hm σ) ((r - σ ^ 2 / 2) * (t₁ : ℝ)))) S_0)
      (Real.exp (-(r * (T : ℝ)))))
  have hYm : StronglyMeasurable[MeasurableSpace.comap (B T - B t₁) inferInstance]
      (fun ω ↦ max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0) := by
    have hcont : Continuous fun y : ℝ ↦ max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        (y / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 := by
      unfold bsTerminal
      fun_prop
    exact hcont.stronglyMeasurable.comp_measurable (comap_measurable _)
  have hmeasΔ : Measurable (B T - B t₁) :=
    ((hB.stronglyAdapted T).measurable.mono (𝓕.le T) le_rfl).sub
      ((hB.stronglyAdapted t₁).measurable.mono (𝓕.le t₁) le_rfl)
  have hfactor : ∀ ω, Real.exp (-(r * (T : ℝ))) *
      max (pathAssets S_0 r σ B () T ω - α * pathAssets S_0 r σ B () t₁ ω) 0
      = (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
        max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 := by
    intro ω
    rw [pathAssets_eq_mul_bsTerminal B hτ S_0 r σ ω,
      mul_comm α (pathAssets S_0 r σ B () t₁ ω), ← mul_sub]
    by_cases hle : bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) ≤ α
    · have hle' : bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α ≤ 0 := sub_nonpos.2 hle
      rw [max_eq_right ((mul_nonpos_iff).2 (Or.inl ⟨hpos₁ ω, hle'⟩)), max_eq_right hle']
      ring
    · have hlt : 0 ≤ bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α :=
        sub_nonneg.2 (le_of_lt (not_le.mp hle))
      rw [max_eq_left (mul_nonneg (hpos₁ ω) hlt), max_eq_left hlt]
      ring
  have hint : Integrable (fun ω ↦ (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
      max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0) Q := by
    have hbound : ∀ ω, ‖(Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
        max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0‖
        ≤ Real.exp (-(r * (T : ℝ))) *
          (pathAssets S_0 r σ B () T ω + α * pathAssets S_0 r σ B () t₁ ω) := by
      intro ω
      have hnn : 0 ≤ (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
          max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
            ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 :=
        mul_nonneg (mul_nonneg (Real.exp_pos _).le (hpos₁ ω)) (le_max_right _ _)
      rw [Real.norm_of_nonneg hnn, ← hfactor ω]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have hαp : 0 ≤ α * pathAssets S_0 r σ B () t₁ ω :=
        mul_nonneg hα.le (hpos₁ ω)
      refine max_le ?_ (by linarith [hposT ω, hαp])
      linarith [hposT ω, hαp]
    refine Integrable.mono' ((hintT.add (hint₁.const_mul α)).const_mul _) ?_
      (ae_of_all _ hbound)
    exact ((hXm.mono (𝓕.le t₁)).mul (hYm.mono hmeasΔ.comap_le)).aestronglyMeasurable
  have hsplit : ∫ ω, (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
      max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
        ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 ∂Q
      = (∫ ω, Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω ∂Q) *
        (∫ ω, max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 ∂Q) := by
    have hmul := condExp_mul_of_indep (𝓕.le t₁) hmeasΔ.comap_le (hB.indep t₁ T ht₁T) hXm hYm
      (hint₁.const_mul _) hYi
    have hmul' : Q[fun ω ↦ (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
        max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
          ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 | 𝓕 t₁]
        =ᵐ[Q] fun ω ↦ (Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω) *
          (∫ ω, max (bsTerminal 1 r σ ((T : ℝ) - (t₁ : ℝ))
            ((B T ω - B t₁ ω) / Real.sqrt ((T : ℝ) - (t₁ : ℝ))) - α) 0 ∂Q) := hmul
    rw [← integral_condExp (𝓕.le t₁), integral_congr_ae hmul', integral_mul_const]
  have hEX : ∫ ω, Real.exp (-(r * (T : ℝ))) * pathAssets S_0 r σ B () t₁ ω ∂Q
      = S_0 * Real.exp (-(r * ((T : ℝ) - (t₁ : ℝ)))) := by
    rw [integral_const_mul, integral_congr_ae
      (ae_of_all _ fun ω ↦ by rw [pathAssets_eq_bsTerminal B ht₁ S_0 r σ ω])]
    have hd := discounted_terminal_eq_S0 hZ₁
    rw [integral_const_mul] at hd
    have hexp : Real.exp (-(r * (T : ℝ)))
        = Real.exp (-(r * (t₁ : ℝ))) * Real.exp (-(r * ((T : ℝ) - (t₁ : ℝ)))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hexp]
    linear_combination Real.exp (-(r * ((T : ℝ) - (t₁ : ℝ)))) * hd
  have hEY := integral_bsCall_payoff_eq_bsCallFormula hZ₂
  rw [integral_const_mul] at hEY
  rw [forwardStartCall, Contract.value_pay]
  simp only [Payoff.eval, scenarioAt]
  rw [integral_congr_ae (ae_of_all _ hfactor), hsplit, hEX, mul_assoc, ← neg_mul, hEY]

/-- **The forward-start call with a continuous dividend yield** (Rubinstein's general formula).
On the asset `pathAssets S₀ (r − q) σ B` that drifts at `r − q` (rate `r`, dividend yield `q`),
discounted at `e^{−rT}`, the value of `forwardStartCall α t₁ T` is
`S₀ e^{−qT} · bsCallFormula α (r − q) σ 1 (T − t₁) = S₀ e^{−qt₁} · bsDivCallFormula α r q σ 1
(T − t₁)`: the discount splits as `e^{−qT} e^{−(r−q)T}`, and the rest is `value_forwardStartCall`
at the rate `r − q`.
At `q = 0` the right side is the statement of `value_forwardStartCall`. -/
theorem value_forwardStartCall_div {Q : Measure Ω} [IsProbabilityMeasure Q]
    {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 Q)
    {S_0 r q α σ : ℝ} {t₁ T : ℝ≥0} (hS₀ : 0 < S_0) (hα : 0 < α) (hσ : 0 < σ)
    (ht₁ : 0 < (t₁ : ℝ)) (hτ : (t₁ : ℝ) < (T : ℝ)) :
    (forwardStartCall α t₁ T).value Q (fun _ _ ↦ Real.exp (-(r * (T : ℝ))))
        (pathAssets S_0 (r - q) σ B)
      = S_0 * Real.exp (-(q * (T : ℝ))) * bsCallFormula α (r - q) σ 1 ((T : ℝ) - (t₁ : ℝ)) := by
  have h := value_forwardStartCall hB (r := r - q) hS₀ hα hσ ht₁ hτ
  simp only [forwardStartCall, Contract.value_pay] at h ⊢
  have hexp : Real.exp (-(r * (T : ℝ)))
      = Real.exp (-(q * (T : ℝ))) * Real.exp (-((r - q) * (T : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  simp_rw [hexp, mul_assoc]
  rw [integral_const_mul, h]
  ring

/-- **The forward-start call in the Black–Scholes market** is worth Rubinstein's closed form
`S₀ · bsCallFormula α r σ 1 (T − t₁)` under the Girsanov pricing measure of the market price of risk
`θ = (m − r)/σ` at any horizon `H` covering the maturity, whatever the physical drift `m`: the
price is the contract's value on the physical asset (`price_market`), which under `Q` reads the
asset as the risk-neutral path (`value_physical_eq_riskNeutral`), and that value is
`value_forwardStartCall`. The hypotheses mirror `price_europeanCall_constGirsanovMeasure` (positive
spot, strike multiple and volatility), with the reset date `t₁` strictly between now and the
maturity `T` and a Girsanov horizon covering the maturity. -/
theorem price_forwardStartCall_constGirsanovMeasure {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W μ) (hWmeas : ∀ t, Measurable (W t))
    {S_0 m r σ α : ℝ} {t₁ T H : ℝ≥0} (hTH : T ≤ H) (hS₀ : 0 < S_0)
    (hα : 0 < α) (hσ : 0 < σ) (ht₁ : 0 < (t₁ : ℝ)) (hτ : (t₁ : ℝ) < (T : ℝ)) :
    (market μ hWmeas S_0 m r σ).price (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
        (forwardStartCall α t₁ T)
      = S_0 * bsCallFormula α r σ 1 ((T : ℝ) - (t₁ : ℝ)) := by
  have hQ : IsProbabilityMeasure (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) :=
    constGirsanovMeasure_isProbabilityMeasure hW hWmeas ((m - r) / σ) H
  have hfix : (forwardStartCall α t₁ T).FixedDated := by
    simp [forwardStartCall, Contract.FixedDated]
  have ht₁H : t₁ ≤ H := by exact_mod_cast hτ.le.trans hTH
  have hval : (forwardStartCall α t₁ T).value
      (constGirsanovMeasure hW hWmeas ((m - r) / σ) H) (fun t _ ↦ Real.exp (-r * t))
      (pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H))
      = (forwardStartCall α t₁ T).value
          (constGirsanovMeasure hW hWmeas ((m - r) / σ) H)
          (fun _ _ ↦ Real.exp (-(r * (T : ℝ))))
          (pathAssets S_0 r σ (girsanovDriver W ((m - r) / σ) H)) := by
    simp only [Contract.value_eq_integral]
    refine integral_congr_ae (.of_forall fun ω ↦ (forwardStartCall α t₁ T).pathPV_congr hfix
      (fun t ht ↦ ?_) fun _ _ ↦ rfl)
    obtain rfl : t = T := by simpa [forwardStartCall, Contract.dates] using ht
    rw [neg_mul]
  rw [price_market, value_physical_eq_riskNeutral hW hWmeas hσ.ne' H _ hfix fun p hp ↦ by
    simp only [forwardStartCall, Contract.obsList, Payoff.obsList, List.append_nil,
      List.nil_append, List.mem_append, List.mem_singleton] at hp
    rcases hp with rfl | rfl <;> assumption, hval]
  exact value_forwardStartCall (isFilteredPreBrownian_girsanovDriver hW hWmeas
    (hW.isFilteredPreBrownian hWmeas) ((m - r) / σ) H)
    hS₀ hα hσ ht₁ hτ

end MathFinLib.Contracts.BlackScholes
