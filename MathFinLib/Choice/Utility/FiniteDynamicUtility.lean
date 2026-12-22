/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Choice.Utility.FiniteLogUtility
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Probability.Martingales.ChangeOfMeasure
public import MathFinLib.Probability.Martingales.DensityConditionalExpectation

/-!
# Dynamic log utility and the numéraire portfolio

The attainable terminal wealths are cash plus the gains of bounded predictable strategies.
In a finite market with full support and no arbitrage, the log-optimal terminal wealth exists
and is unique. Its normalized marginal utility determines an equivalent martingale measure
for the discounted price process. The physical law is the change of numéraire from that
pricing law using the optimal wealth. This makes the ratio of any self-financing wealth to the
log-optimal wealth a physical martingale, with both processes frozen at the trading horizon.

## Main results

* `exists_isEMM_of_dynamicLogOptimal`: the reciprocal of the optimal wealth gives the
  singleton masses of an equivalent martingale measure.
* `noArbitrage_iff_existsUnique_dynamicLogOptimal`: no arbitrage is equivalent to the
  existence of a unique positive optimal terminal wealth at positive capital.
* `martingale_div_dynamicLogOptimal`: any strategy attaining that optimum has
  positive wealth throughout trading, and deflating any other predictable trading wealth
  by it gives a physical martingale.

## References

* [J. B. Long, *The numeraire portfolio*][Long1990].
* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §5.2 and §5.3.

## Tags

dynamic utility maximization, numéraire portfolio, equivalent martingale measure, predictable
trading, MSC 60G44, MSC 91G10, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {Ω F : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Finite Ω]
  [Nonempty Ω] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
  {w : ℝ} {X : Ω → ℝ}

omit [Finite Ω] [Nonempty Ω] in
private theorem expectedLog_eq_integral [Fintype Ω] (Y : Ω → ℝ) :
    expectedUtility Finset.univ (Real.log ∘ Y) (fun ω ↦ P.real {ω}) =
      ∫ ω, Real.log (Y ω) ∂P :=
  expectedUtility_univ_real_eq_integral P _

/-- At a positive dynamic log optimum, normalized marginal utility gives the singleton
masses of an EMM for the underlying discounted assets. In particular, one-step trades on
information events test the martingale condition at each date. -/
theorem exists_isEMM_of_dynamicLogOptimal
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) (hw : 0 < w)
    (hX : X ∈ wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω})
    (hmax : IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂P)
      (wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω}) X) :
    ∃ Q, IsEMM 𝓕 P S T Q ∧ ∀ ω, Q.real {ω} = P.real {ω} * w / X ω := by
  let _ := Fintype.ofFinite Ω
  have he : (fun Y ↦ expectedUtility Finset.univ (Real.log ∘ Y) (fun ω ↦ P.real {ω})) =
      (fun Y ↦ ∫ ω, Real.log (Y ω) ∂P) := funext (expectedLog_eq_integral (P := P))
  rw [← he] at hmax
  have hp (ω : Ω) : 0 < P.real {ω} := ENNReal.toReal_pos (hP ω).ne' (measure_ne_top P _)
  have hq := (isMaxOn_logUtility_iff_mem_pricingProbVectorsForGains hp (by simp) hX).1 hmax
  exact exists_isEMM_real_singleton_tradedGainsSubmodule hS hP
    (fun ω ↦ div_pos (mul_pos (hp ω) hw) (hX.2 ω)) hq.2.1 hq.2.2

/-- In a finite full-support dynamic market, absence of arbitrage is equivalent to the
existence of a unique positive terminal wealth maximizing log utility from capital `w > 0`. -/
theorem noArbitrage_iff_existsUnique_dynamicLogOptimal
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) (hw : 0 < w) :
    NoArbitrage 𝓕 P S T ↔ ∃! X,
      X ∈ wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω} ∧
      IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂P)
        (wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω}) X := by
  refine ⟨fun hNA ↦ ?_, fun he ↦ ?_⟩
  · let _ := Fintype.ofFinite Ω
    obtain ⟨Q, hQ⟩ := (ftap_finite_tradedGains hS hP).1 hNA
    have hp (ω : Ω) : 0 < P.real {ω} := ENNReal.toReal_pos (hP ω).ne' (measure_ne_top P _)
    simpa only [expectedLog_eq_integral] using
      existsUnique_isMaxOn_logUtility (w := w) hp
        hQ.mem_pricingProbVectorsForGains (hQ.positive_state_weights hP) hw
  · obtain ⟨X, hX, hmax⟩ := he.exists
    obtain ⟨Q, hQ, _⟩ := exists_isEMM_of_dynamicLogOptimal hS hP hw hX hmax
    exact hQ.noArbitrage

/-- A predictable strategy attaining the positive log optimum has positive wealth at
every date. Under the physical law, the ratio of any self-financing wealth to this
optimal wealth is a martingale up to the horizon. Both wealth processes are in units
of the original numéraire before taking the ratio. -/
theorem martingale_div_dynamicLogOptimal
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n)) (hP : ∀ ω, 0 < P {ω}) (hw : 0 < w)
    {φ : ℕ → Ω → F} (hφ : ∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1)))
    (hbφ : ∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K)
    (hpos : ∀ ω, 0 < w + martingaleTransform φ S T ω)
    (hmax : IsMaxOn (fun Y ↦ ∫ ω, Real.log (Y ω) ∂P)
      (wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω})
        (fun ω ↦ w + martingaleTransform φ S T ω)) :
    (∀ n ≤ T, ∀ ω, 0 < w + martingaleTransform φ S n ω) ∧
    ∀ (v : ℝ) (ψ : ℕ → Ω → F),
      (∀ n < T, StronglyMeasurable[𝓕 n] (ψ (n + 1))) →
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖ψ n ω‖ ≤ K) →
      Martingale (fun n ω ↦ (v + martingaleTransform ψ S (min n T) ω) /
        (w + martingaleTransform φ S (min n T) ω)) 𝓕 P := by
  have hX : (fun ω ↦ w + martingaleTransform φ S T ω) ∈
      wealthsFromGains (tradedGainsSubmodule 𝓕 S T) w ∩ {Y | ∀ ω, 0 < Y ω} :=
    ⟨mem_wealthsFromGains_iff.2 ⟨_, martingaleTransform_mem_tradedGains hφ hbφ, rfl⟩, hpos⟩
  obtain ⟨Q, hQ, hmass⟩ := exists_isEMM_of_dynamicLogOptimal hS hP hw hX hmax
  have := hQ.isProb
  obtain ⟨U, hU, hUeq⟩ := hQ.exists_martingale_gains_eq_through_horizon hφ hbφ
  let W (n : ℕ) (ω : Ω) := w + U n ω
  have hW : Martingale W 𝓕 Q := (martingale_const 𝓕 Q w).add hU
  have hWeq (n : ℕ) (hn : n ≤ T) (ω : Ω) : W n ω = w + martingaleTransform φ S n ω := by
    rw [show W n ω = w + U n ω from rfl, hUeq n hn]
  have hWT (ω : Ω) : 0 < W T ω := by rw [hWeq _ le_rfl]; exact hpos ω
  have hWpos (n : ℕ) (hn : n ≤ T) (ω : Ω) : 0 < W n ω := by
    apply (ae_iff_forall_of_singleton_ne_zero (fun ω ↦ (hP ω).ne')).1 _ ω
    apply hQ.ac'.ae_le
    filter_upwards [condExp_pos_of_ae_pos (𝓕.le n) (hW.integrable T) (.of_forall hWT),
      hW.condExp_ae_eq hn] with ω hpos heq
    exact heq ▸ hpos
  refine ⟨fun n hn ω ↦ hWeq n hn ω ▸ hWpos n hn ω, fun v ψ hψ hbψ ↦ ?_⟩
  obtain ⟨U', hU', hU'eq⟩ := hQ.exists_martingale_gains_eq_through_horizon hψ hbψ
  let V (n : ℕ) (ω : Ω) := v + U' n ω
  have hV : Martingale V 𝓕 Q := (martingale_const 𝓕 Q v).add hU'
  have htilt : P = Q.withDensity (fun ω ↦ ENNReal.ofReal (W T ω / w)) := by
    refine Measure.ext_of_singleton fun ω ↦ ?_
    rw [withDensity_apply _ (measurableSet_singleton ω), lintegral_singleton,
      ← ENNReal.ofReal_toReal (measure_ne_top Q {ω}),
      ← ENNReal.ofReal_mul (div_nonneg (hWT ω).le hw.le)]
    change P {ω} = ENNReal.ofReal (W T ω / w * Q.real {ω})
    rw [hmass, ← hWeq _ le_rfl,
      show W T ω / w * (P.real {ω} * w / W T ω) = P.real {ω} by
        field_simp [hw.ne', (hWT ω).ne']]
    exact (ENNReal.ofReal_toReal (measure_ne_top P {ω})).symm
  have hZ : Martingale (fun n ω ↦ W n ω / w) 𝓕 Q := by
    simpa only [Pi.smul_def, smul_eq_mul, inv_mul_eq_div] using hW.smul w⁻¹
  have hM : Martingale (fun n ω ↦ V n ω / w) 𝓕 Q := by
    simpa only [Pi.smul_def, smul_eq_mul, inv_mul_eq_div] using hV.smul w⁻¹
  have hr := martingale_min_withDensity_of_ae_martingale (D := fun n ω ↦ V n ω / W n ω) T
    (((hW.stronglyMeasurable T).measurable.mono (𝓕.le T) le_rfl).div_const w)
    (fun ω ↦ div_nonneg (hWT ω).le hw.le)
    (fun n ↦ ((hV.stronglyMeasurable n).measurable.div
      (hW.stronglyMeasurable n).measurable).stronglyMeasurable)
    hZ hM (fun n hn ↦ .of_forall fun ω ↦ by field_simp [(hWpos n hn ω).ne'])
    (fun _ _ ↦ Integrable.of_finite)
  rw [← htilt] at hr
  convert hr using 1
  ext n ω
  rw [hWeq _ (min_le_right _ _)]
  change (v + martingaleTransform ψ S (min n T) ω) /
      (w + martingaleTransform φ S (min n T) ω) =
      (v + U' (min n T) ω) / (w + martingaleTransform φ S (min n T) ω)
  rw [hU'eq _ (min_le_right _ _)]

end MathFinLib
