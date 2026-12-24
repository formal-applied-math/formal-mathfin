/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.BlackScholesChooser
public import MathFinLib.Models.BlackScholes.BSCallHypFromBrownian
public import MathFinLib.Models.BlackScholes.ChooserComposition
public import MathFinLib.Models.Jumps.JumpDiffusionBrownian
public import MathFinLib.Models.Jumps.JumpDiffusionMixing
public import MathFinLib.Probability.Martingales.MartingaleSetIntegral

/-!
# The chooser option on a Brownian filtration: the Markov step derived

`chooser_price_eq_expected_payoff` (`ChooserComposition.lean`) prices the chooser from the
chooser-date values `C_t = bsCallFormula K r σ S_t (T − t)` and `P_t = bsPutFormula K r σ S_t (T −
t)`, *taking*
those to be the values of the call and the put at `t`. On a filtered Brownian motion that step is
a theorem: `IsFilteredPreBrownian.condExp_call_eq_bsCallFormula` and `condExp_put_eq_bsPut` (the
jump-diffusion at rate `0`, `JumpDiffusionProcess.condExp_comp`) say that given `𝓕_t` the
discounted call and put payoffs at `T` are worth `C_t` and `P_t`.

Here the chooser is written as the payoff it is. The holder, knowing `𝓕_t`, takes the call if
its value is at least the put's and the put otherwise; the payoff at `T` is the call payoff on
that event and the put payoff off it. Its discounted mean is the chooser price. The proof is the
tower property for a choice made with the information `𝓕_t`
(`integral_indicator_add_indicator_compl_condExp`): on the `𝓕_t`-measurable event the payoffs
may be replaced by their conditional values, and what is left is
`chooser_price_eq_expected_payoff`.

## Main results

* `integral_chooser_brownian`: for a filtered Brownian motion, the discounted expected payoff of
  the call-or-put chosen at `t` by comparing `C_t` and `P_t` is `chooserPrice S₀ K r σ T t`.
* `integral_chooser_brownian_eq_value`: that payoff is worth what the chooser contract
  `Contracts.chooser K r T t` (the call at `T` and the put at `t` that replicate it) is worth.

## References

* [M. Rubinstein, *Options for the undecided*][Rubinstein1991]
* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], 4.5

## Tags

chooser option, Markov property, conditional expectation, tower property, Black–Scholes model,
Brownian filtration, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {𝓕 : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The chooser option on a Brownian filtration.** Let `B` be a filtered Brownian motion,
`S_u = S₀e^{(r − σ²/2)u + σB_u}`, `0 < t < T`, and let `C_t = bsCallFormula K r σ S_t (T − t)`,
`P_t = bsPutFormula K r σ S_t (T − t)` be the Black–Scholes call and put prices at `t`. The holder
who
chooses at `t` takes the call when `P_t ≤ C_t` and the put otherwise, so is paid
`(S_T − K)⁺` on `{P_t ≤ C_t}` and `(K − S_T)⁺` off it. The discounted expected payoff is

  `𝔼[e^{−rT}·payoff] = chooserPrice S₀ K r σ T t = bsCallFormula K r σ S₀ T + bsPutFormula (K
  e^{−r(T−t)}) r σ S₀ t`.

The prices `C_t`, `P_t` are not assumed to be the conditional values of the call and the put:
they are, given `𝓕_t` (`IsFilteredPreBrownian.condExp_call_eq_bsCallFormula`,
`condExp_put_eq_bsPut`), and
the tower property for the `𝓕_t`-measurable choice
(`integral_indicator_add_indicator_compl_condExp`) reduces the payoff to
`e^{−rt}max(C_t, P_t)`, whose mean is `chooser_price_eq_expected_payoff`. -/
theorem integral_chooser_brownian (hB : IsFilteredPreBrownian B 𝓕 P) {S_0 K r σ : ℝ}
    (hS : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ)
    {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) :
    ∫ ω, rexp (-r * T) *
        (if bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t)
            ≤ bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t) then
          max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0
        else max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) ∂P
      = chooserPrice S_0 K r σ T t := by
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht
  have hT' : (0 : ℝ) < T := ht'.trans (NNReal.coe_lt_coe.2 htT)
  have htT' : (t : ℝ) < T := NNReal.coe_lt_coe.2 htT
  have hτ : ((T - t : ℝ≥0) : ℝ) = (T : ℝ) - t := NNReal.coe_sub htT.le
  -- the conditional values of the call and the put at `t`
  haveI := hB
  have hcall := IsFilteredPreBrownian.condExp_call_eq_bsCallFormula (P := P) (𝓕 := 𝓕) (B := B) (r :=
    r)
    hS hK hσ htT
  have hput := IsFilteredPreBrownian.condExp_put_eq_bsPut (P := P) (𝓕 := 𝓕) (B := B) (r := r)
    hS hK hσ htT
  rw [hτ] at hcall hput
  replace hput : P[fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
        max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 | 𝓕 t]
      =ᵐ[P] fun ω ↦ bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t)
        :=
    hput.trans (ae_of_all _ fun ω ↦ by simp only [bsPutFormula, neg_mul])
  -- the spot at a positive date is `bsTerminal` of the standardised Brownian value
  have hyp {u : ℝ≥0} (hu : 0 < (u : ℝ)) :
      BSCallHyp P S_0 K r σ u (fun ω ↦ B u ω / Real.sqrt u) := by
    simpa using BSCallHyp.of_isPreBrownian P B hB.toIsPreBrownianReal hS hK hσ hu
  have hSu {u : ℝ≥0} (hu : 0 < (u : ℝ)) (ω : Ω) :
      bsTerminal S_0 r σ u (B u ω / Real.sqrt u)
        = S_0 * rexp ((r - σ ^ 2 / 2) * u + σ * B u ω) := by
    simpa using bsTerminal_via_brownian B (S_0 := S_0) (r := r) (σ := σ) hu ω
  have hST : Integrable (fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) P :=
    (integrable_bsTerminal (hyp hT').Z_law S_0 r σ T).congr (ae_of_all _ (hSu hT'))
  have hYc : Integrable (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
      max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0) P :=
    ((hST.sub' (integrable_const K)).pos_part).const_mul _
  have hYp : Integrable (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
      max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) P :=
    (((integrable_const K).sub' hST).pos_part).const_mul _
  -- the event `{P_t ≤ C_t}` is `𝓕_t`-measurable
  have hSt : Measurable[𝓕 t] fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω) :=
    (Real.measurable_exp.comp (((hB.stronglyAdapted t).measurable.const_mul σ).const_add
      ((r - σ ^ 2 / 2) * t))).const_mul S_0
  have hAset : MeasurableSet {x : ℝ | bsPutFormula K r σ x ((T : ℝ) - t) ≤ bsCallFormula K r σ x ((T
    : ℝ) - t)} :=
    measurableSet_le (measurable_bsPutFormula_spot K r σ _) (measurable_bsCallFormula_spot K r σ _)
  obtain ⟨A, hAdef⟩ : ∃ A : Set Ω, A = (fun ω ↦ S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ⁻¹'
      {x : ℝ | bsPutFormula K r σ x ((T : ℝ) - t) ≤ bsCallFormula K r σ x ((T : ℝ) - t)} := ⟨_, rfl⟩
  have hA : MeasurableSet[𝓕 t] A := hAdef ▸ hSt hAset
  have hmem (ω : Ω) : ω ∈ A ↔
      bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t)
        ≤ bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t) := by
    rw [hAdef]
    exact Iff.rfl
  haveI : IsFiniteMeasure (P.trim (𝓕.le t)) := isFiniteMeasure_trim _
  have key := integral_indicator_add_indicator_compl_condExp (𝓕.le t) hA hYc hYp
  have hexp : rexp (-r * T) = rexp (-r * t) * rexp (-r * ((T : ℝ) - t)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  -- pay the call on `A` and the put off it, discounted to `t`
  have hpt (ω : Ω) : rexp (-r * T) *
      (if bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t)
          ≤ bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t) then
        max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0
      else max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0)
      = rexp (-r * t) * (A.indicator (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
          max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0) ω
        + Aᶜ.indicator (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
          max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) ω) := by
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simp [h]), if_pos ((hmem ω).1 h),
        hexp]
      ring
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h),
        if_neg (mt (hmem ω).2 h), hexp]
      ring
  -- the conditional values are `C_t` and `P_t`, and the chosen one is the larger
  have hmax : ∀ᵐ ω ∂P, A.indicator (P[fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
        max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0 | 𝓕 t]) ω
      + Aᶜ.indicator (P[fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
        max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0 | 𝓕 t]) ω
      = max (bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t))
          (bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t)) := by
    filter_upwards [hcall, hput] with ω h₁ h₂
    by_cases h : ω ∈ A
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem (by simp [h]), h₁, add_zero,
        max_eq_left ((hmem ω).1 h)]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_mem (Set.mem_compl h), h₂, zero_add,
        max_eq_right (not_le.1 (mt (hmem ω).2 h)).le]
  calc _ = ∫ ω, rexp (-r * t) * (A.indicator (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
          max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0) ω
        + Aᶜ.indicator (fun ω ↦ rexp (-r * ((T : ℝ) - t)) *
          max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) ω) ∂P :=
        integral_congr_ae (ae_of_all _ hpt)
    _ = rexp (-r * t) * ∫ ω, max (bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω))
          ((T : ℝ) - t)) (bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω))
          ((T : ℝ) - t)) ∂P := by
        rw [integral_const_mul, key]
        exact congrArg _ (integral_congr_ae hmax)
    _ = chooserPrice S_0 K r σ T t := by
        have := chooser_formula_eq_expected_payoff (hyp ht') htT'
        simp only [hSu ht'] at this
        rw [integral_const_mul] at this
        exact this

/-- **The holder's choice is worth the chooser contract.** On a filtered Brownian motion, the
discounted expected payoff of the call-or-put chosen at `t` (`integral_chooser_brownian`) equals
the value of the reified chooser `Contracts.chooser K r T t`, the call at `T` together with the put
at `t` that replicate it, on the geometric Brownian path `pathAssets S₀ r σ B` at the discount
`e^{−ru}`: both are `chooserPrice S₀ K r σ T t`. -/
theorem integral_chooser_brownian_eq_value (hB : IsFilteredPreBrownian B 𝓕 P) {S_0 K r σ : ℝ}
    (hS : 0 < S_0) (hK : 0 < K) (hσ : 0 < σ) {t T : ℝ≥0} (ht : 0 < t) (htT : t < T) :
    ∫ ω, rexp (-r * T) *
        (if bsPutFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t)
            ≤ bsCallFormula K r σ (S_0 * rexp ((r - σ ^ 2 / 2) * t + σ * B t ω)) (T - t) then
          max (S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω) - K) 0
        else max (K - S_0 * rexp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0) ∂P
      = (Contracts.chooser K r T t).value P (fun u _ ↦ rexp (-r * u))
          (Contracts.BlackScholes.pathAssets S_0 r σ B) :=
  (integral_chooser_brownian hB hS hK hσ ht htT).trans
    (Contracts.BlackScholes.value_chooser hB.toIsPreBrownianReal
      (NNReal.coe_pos.2 (ht.trans htT)) (NNReal.coe_pos.2 ht) hS hK hσ).symm
