/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.Jumps.JumpDiffusionLevy
public import MathFinLib.Models.Jumps.JumpDiffusionThinning
public import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamily
public import MathFinLib.Probability.Jumps.PoissonInterarrivalIID
public import MathFinLib.Probability.Martingales.Semimartingale.StochasticExponential
import MathFinLib.Probability.Brownian.Ito.Filtered.BrownianFamilySpace

/-!
# The price of a jump-diffusion as one process, and its equation

The library describes a jump-diffusion twice. `JumpDiffusionHyp` is the model at one maturity: a
normal sample, a Poisson count and a sequence of jump sizes. `JumpDiffusionProcess` is a log-price
known by the laws of its increments. This file joins them by a third description, the one of the
stochastic differential equation: a Brownian motion `W`, a Poisson process `N` and the log-jump
sizes `J_0, J_1, …` on one probability space with one filtration (`JumpDiffusionDrivers`).

* At each maturity `T > 0` the drivers `W_T / √T`, `N_T` and `J` satisfy `JumpDiffusionHyp`
  (`JumpDiffusionDrivers.jumpDiffusionHyp`), so the prices of the one-date model hold for them.
* The log-price `b t + σ W_t + ∑_{i < N_t} J_i` is a `JumpDiffusionProcess`
  (`JumpDiffusionDrivers.jumpDiffusionProcess`).
* Independent `W`, `N` and `J` are drivers for the filtration which they generate
  (`JumpDiffusionDrivers.of_indepFun`). Drivers with a complete filtration exist for every jump rate
  and every law of the jump sizes (`exists_jumpDiffusionDrivers`).

With drivers, the price has paths, and the equation of the model can be stated. Let `k` be the rate
of the drift correction. The returns are `X_t = (r - k) t + σ W_t + ∑_{i < N_t} (e^{J_i} - 1)`
(`jumpDiffusionReturns`) and the price is
`S_t = S₀ exp ((r - σ² / 2) t - k t + σ W_t + ∑_{i < N_t} J_i)` (`jumpDiffusionPrice`). Then
`dS = S₋ dX` (`JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral`): the gain per unit held
is earned on the price before the jump. The price at each date is the terminal price
`jumpDiffusionTerminal` of the library for the drift correction `k t`
(`JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_terminal`), and the discounted price is a martingale
exactly for `k = Λ (𝔼[e^J] - 1)` (`JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff`).

The equation is a case of the stochastic exponential. For any adapted compound sum
`∑_{i < N_t} U_i`, with relative jumps `U_i` of any sign and size and of any law, the stochastic
exponential of `b t + σ W_t + ∑_{i < N_t} U_i` is
`exp ((b - σ² / 2) t + σ W_t) ∏_{i < N_t} (1 + U_i)` (`stochasticExp_jumpDiffusion_ae_eq`). It
solves the equation also when some `1 + U_i` is negative or `0`
(`jumpDiffusion_ae_eq_add_integral`), as for the value of a leveraged position. Such a position is
ruined at the first jump with `U_i ≤ -1`, and the probability of this is explicit
(`JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos`).

## Main definitions

* `jumpDiffusionPast`: what `W`, `N` and `J` show at time `t`.
* `jumpDiffusionPeriod`: the data of the period `(s, t]`, a point of the canonical space.
* `JumpDiffusionDrivers`: Brownian motion, Poisson process and jump sizes for one filtration.
* `jumpDiffusionReturns`, `jumpDiffusionPrice`: the returns and the price of the model.

## Main results

* `JumpDiffusionDrivers.jumpDiffusionProcess`, `JumpDiffusionDrivers.jumpDiffusionHyp`: the link
  with the two descriptions of the library.
* `JumpDiffusionDrivers.of_indepFun`, `exists_jumpDiffusionDrivers`: drivers exist.
* `IsPoissonProcess.jumpDiffusionProcess_compoundSum`: a Poisson process and independent sizes give
  a jump-diffusion with `b = σ = 0`.
* `isIntegrator_jumpDiffusion`, `JumpDiffusionDrivers.isIntegrator_returns`: the returns are an
  integrator.
* `exists_isIntegralOperator_jumpDiffusion`, `stochasticExp_jumpDiffusion_ae_eq`,
  `jumpDiffusion_ae_eq_add_integral`: integral, stochastic exponential and equation for adapted
  relative jumps.
* `JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_add_integral`: `dS = S₋ dX`.
* `JumpDiffusionDrivers.jumpDiffusionPrice_ae_eq_terminal`: the price at a date is
  `jumpDiffusionTerminal`.
* `JumpDiffusionDrivers.martingale_jumpDiffusionPrice_iff`: the discounted price is a martingale if
  and only if the drift is compensated.
* `JumpDiffusionDrivers.measure_forall_stochasticExp_pos`,
  `JumpDiffusionDrivers.measure_exists_stochasticExp_nonpos`: the probability that a position which
  earns given relative jumps survives until `T`, and that it is ruined.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [R. C. Merton, *Option pricing when underlying stock returns are discontinuous*][Merton1976]

## Tags

jump-diffusion, Merton model, Poisson process, compound Poisson process, stochastic exponential,
stochastic differential equation with jumps, MSC 60G51, MSC 60H10, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Set Function
open scoped NNReal ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℕ} {J : ℕ → Ω → ℝ} {Λ : ℝ≥0} {ν : Measure ℝ}

/-- What a jump-diffusion shows up to time `t`: the Brownian motion, the number of jumps and the
sizes of the jumps so far, with `0` for the jumps which are still to come. -/
noncomputable def jumpDiffusionPast (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (t : ℝ≥0)
    (ω : Ω) : ℝ × ℕ × (ℕ → ℝ) :=
  (W t ω, N t ω, fun i ↦ if i < N t ω then J i ω else 0)

/-- The data of a jump-diffusion over the period `(s, t]`, as a point of the canonical space of
`jumpDiffusionMeasure`: the normal sample `(W_t - W_s) / √(t - s)`, the number `N_t - N_s` of jumps,
and the sizes of the jumps after the first `N_s`. -/
noncomputable def jumpDiffusionPeriod (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ)
    (s t : ℝ≥0) (ω : Ω) : ℝ × ℕ × (ℕ → ℝ) :=
  ((W t ω - W s ω) / √(t - s : ℝ≥0), N t ω - N s ω, fun i ↦ J (N s ω + i) ω)

/-- **The drivers of a jump-diffusion**: a Brownian motion `W` with continuous paths, a Poisson
process `N` of rate `Λ` and log-jump sizes `J_0, J_1, …`, for one filtration `𝓕`. At time `t` the
filtration knows `W_t`, `N_t` and the first `N_t` sizes. For `s < t` the data of the period
`(s, t]`, that is `W_t - W_s`, `N_t - N_s` and the sizes after the first `N_s`, are independent of
`𝓕_s` and have the law of the canonical model `jumpDiffusionMeasure` with mean count `Λ (t - s)`:
the three are independent, and the sizes are independent with law `ν`.

The filtration may be larger than the one which `W`, `N` and `J` generate. For that one the
structure follows from the independence of `W`, `N` and `J` (`JumpDiffusionDrivers.of_indepFun`).
The paths of `W` are continuous and those of `N` right-continuous and nondecreasing at every `ω`,
where textbooks ask for almost every `ω`. The rate `Λ = 0` is allowed. The law `ν` is meant to be a
probability measure; the theorems which use it ask for this. -/
structure JumpDiffusionDrivers (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ)
    (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ) (Λ : ℝ≥0) (ν : Measure ℝ) : Prop where
  /-- `W` is a Brownian motion of the filtration. -/
  brownian : IsFilteredPreBrownian W 𝓕 P
  /-- The paths of `W` are continuous. -/
  continuous : ∀ ω, Continuous (W · ω)
  /-- `N` is a Poisson process of rate `Λ`. -/
  poisson : IsPoissonProcess N Λ P
  /-- The jumps so far are known. -/
  adapted : ∀ t, Measurable[𝓕 t] (jumpDiffusionPast W N J t)
  /-- The data of a period are independent of the past. -/
  indep : ∀ s t, s < t →
    Indep (MeasurableSpace.comap (jumpDiffusionPeriod W N J s t) inferInstance) (𝓕 s) P
  /-- The data of a period have the law of the canonical model. -/
  law : ∀ s t, s < t →
    HasLaw (jumpDiffusionPeriod W N J s t) (jumpDiffusionMeasure (Λ * (t - s)) ν) P

/-- What is seen at time `t` is measurable for a σ-algebra which makes `W_t`, `N_t` and the sizes
measurable. -/
lemma measurable_jumpDiffusionPast {m : MeasurableSpace Ω} {t : ℝ≥0} (hW : Measurable[m] (W t))
    (hN : Measurable[m] (N t)) (hJ : ∀ i, Measurable[m] (J i)) :
    Measurable[m] (jumpDiffusionPast W N J t) :=
  hW.prodMk (hN.prodMk (Measurable.of_eval fun i ↦
    Measurable.ite (hN (MeasurableSet.of_discrete (s := Ioi i))) (hJ i) measurable_const))

/-- The increment of the log-price over a period is the log-return of the canonical model at the
data of the period. -/
lemma jumpDiffusionLogReturn_jumpDiffusionPeriod {ω : Ω} (hN : Monotone (N · ω)) (b σ : ℝ)
    {s t : ℝ≥0} (hst : s < t) :
    jumpDiffusionLogReturn b σ (t - s) (jumpDiffusionPeriod W N J s t ω)
      = (b * t + σ * W t ω + compoundSum (N t) J ω)
        - (b * s + σ * W s ω + compoundSum (N s) J ω) := by
  have h1 : √((t - s : ℝ≥0) : ℝ) * ((W t ω - W s ω) / √((t - s : ℝ≥0) : ℝ)) = W t ω - W s ω :=
    mul_div_cancel₀ _ (Real.sqrt_pos.2 (NNReal.coe_pos.2 (tsub_pos_of_lt hst))).ne'
  have h2 := Finset.sum_range_add (J · ω) (N s ω) (N t ω - N s ω)
  rw [Nat.add_sub_cancel' (hN hst.le)] at h2
  simp only [jumpDiffusionLogReturn, jumpDiffusionPeriod, compoundSum, mul_assoc σ, h1, h2]
  rw [NNReal.coe_sub hst.le]
  ring

namespace JumpDiffusionDrivers

/-- Drivers live on a probability space, because the laws of a Brownian motion are probability
measures. -/
lemma isProbabilityMeasure (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) : IsProbabilityMeasure P :=
  h.brownian.isGaussianProcess.isProbabilityMeasure

/-- **Compound sums of a function of the jump sizes are adapted**: `∑_{i < N_t} f (J_i)` for a
measurable `f`. The filtration knows the sizes of the jumps up to `t`. -/
theorem stronglyAdapted_compoundSum (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) {f : ℝ → ℝ}
    (hf : Measurable f) : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) fun i ω ↦ f (J i ω) := by
  intro t
  have h1 : (compoundSum (N t) fun i ω ↦ f (J i ω))
      = (fun p : ℕ × (ℕ → ℝ) ↦ ∑ i ∈ Finset.range p.1, p.2 i)
        ∘ (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ (p.2.1, fun i ↦ f (p.2.2 i))) ∘ jumpDiffusionPast W N J t := by
    ext ω
    exact Finset.sum_congr rfl fun i hi ↦
      congrArg f (ite_eq_left (Finset.mem_range.1 hi)).symm
  change StronglyMeasurable[𝓕 t] (compoundSum (N t) fun i ω ↦ f (J i ω))
  rw [h1]
  exact (measurable_sum_range_prod.comp ((show Measurable fun p : ℝ × ℕ × (ℕ → ℝ) ↦
    (p.2.1, fun i ↦ f (p.2.2 i)) by fun_prop).comp (h.adapted t))).stronglyMeasurable

/-- **The log-price of the drivers is a jump-diffusion process**: `b t + σ W_t + ∑_{i < N_t} J_i` is
a `JumpDiffusionProcess` for the filtration of the drivers. -/
theorem jumpDiffusionProcess (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) [IsProbabilityMeasure ν]
    (b σ : ℝ) :
    JumpDiffusionProcess P 𝓕 (fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) J ω) b σ Λ ν := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hinc {s t : ℝ≥0} (hst : s < t) :
      (fun ω ↦ (b * t + σ * W t ω + compoundSum (N t) J ω)
        - (b * s + σ * W s ω + compoundSum (N s) J ω))
        = jumpDiffusionLogReturn b σ (t - s) ∘ jumpDiffusionPeriod W N J s t := funext fun ω ↦
    (jumpDiffusionLogReturn_jumpDiffusionPeriod (h.poisson.mono ω) b σ hst).symm
  refine ⟨fun t ↦ ?_, ?_, fun s t hst ↦ ?_, fun s t hst ↦ ?_⟩
  · exact (stronglyMeasurable_const.add ((h.brownian.stronglyAdapted t).const_mul σ)).add
      (h.stronglyAdapted_compoundSum measurable_id t)
  · filter_upwards [h.brownian.eval_zero_ae_eq_zero] with ω h0
    simp [h0, h.poisson.zero, compoundSum]
  · obtain rfl | hst := hst.eq_or_lt
    · simp only [sub_self, MeasurableSpace.comap_const]
      exact indep_bot_left _
    · rw [hinc hst, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left (h.indep s t hst)
        (MeasurableSpace.comap_mono (measurable_jumpDiffusionLogReturn b σ (t - s)).comap_le)
  · obtain rfl | hst := hst.eq_or_lt
    · simp only [sub_self, tsub_self, jumpDiffusionIncrementLaw_time_zero]
      exact hasLaw_dirac_of_ae_eq (.of_forall fun _ ↦ rfl)
    · rw [hinc hst]
      exact HasLaw.comp ⟨(measurable_jumpDiffusionLogReturn b σ (t - s)).aemeasurable, rfl⟩
        (h.law s t hst)

/-- **At each maturity the drivers are the one-date model**: for `T > 0` the normal sample
`W_T / √T`, the count `N_T` with mean `Λ T` and the sizes `J` satisfy `JumpDiffusionHyp`, and the
sizes have the law `ν`. -/
theorem jumpDiffusionHyp (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) [IsProbabilityMeasure ν]
    {T : ℝ≥0} (hT : 0 < T) :
    JumpDiffusionHyp P (Λ * T) (fun ω ↦ W T ω / √T) (N T) J ∧ HasLaw (J 0) ν P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have h1 := h.law 0 T hT
  rw [tsub_zero] at h1
  refine jumpDiffusionHyp_and_hasLaw_iff.2 (h1.congr ?_)
  filter_upwards [h.brownian.eval_zero_ae_eq_zero] with ω h0
  simp [jumpDiffusionPeriod, h0, h.poisson.zero]

/-- **The null sets may be added to the filtration.** Then the filtration is complete if the measure
is (`ItoLocalMartingale.isComplete_nullAugmentation`). -/
theorem nullAugmentation (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) :
    JumpDiffusionDrivers P (ItoLocalMartingale.nullAugmentation 𝓕 P) W N J Λ ν where
  brownian :=
    have : IsProbabilityMeasure P := h.isProbabilityMeasure
    (FilteredIto.CommonNoise.IsBrownianFamily.singleton h.brownian).nullAugmentation.filtered ()
  continuous := h.continuous
  poisson := h.poisson
  adapted t := (h.adapted t).mono le_sup_left le_rfl
  indep s t hst := indep_sup_nullsAlg (h.indep s t hst)
  law := h.law

/-- **Independent drivers.** Let `W` be a Brownian motion with continuous paths, `N` a Poisson
process of rate `Λ` and `J` a sequence of independent log-jump sizes of law `ν`, and let the three
be independent. Then they drive a jump-diffusion, for the filtration which they generate: at time
`t` one knows `W` and `N` up to `t` and the first `N_t` jump sizes.

The data of the period `(s, t]` are those of the canonical model read at the random index `N_s`,
which the past knows (`hasLaw_and_indep_of_random_index`). -/
theorem of_indepFun [IsProbabilityMeasure P] (hW : IsPreBrownianReal W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous (W · ω)) (hN : IsPoissonProcess N Λ P)
    (hJm : ∀ i, Measurable (J i)) (hJ : iIndepFun J P) (hν : ∀ i, HasLaw (J i) ν P)
    (hWNJ : IndepFun (fun ω t ↦ W t ω) (fun ω ↦ (fun t ↦ N t ω, fun i ↦ J i ω)) P)
    (hNJ : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ J i ω) P) :
    JumpDiffusionDrivers P (Filtration.natural (jumpDiffusionPast W N J) fun t ↦
        (measurable_jumpDiffusionPast (hWm t) (hN.measurable t) hJm).stronglyMeasurable)
      W N J Λ ν := by
  have hRm (t : ℝ≥0) : StronglyMeasurable (jumpDiffusionPast W N J t) :=
    (measurable_jumpDiffusionPast (hWm t) (hN.measurable t) hJm).stronglyMeasurable
  set 𝓖 := Filtration.natural (jumpDiffusionPast W N J) hRm
  have had (t : ℝ≥0) : Measurable[𝓖 t] (jumpDiffusionPast W N J t) :=
    (Filtration.stronglyAdapted_natural hRm t).measurable
  have hW' := hW.isFilteredPreBrownian hWm
  have key {s t : ℝ≥0} (hst : s < t) :
      HasLaw (jumpDiffusionPeriod W N J s t) (jumpDiffusionMeasure (Λ * (t - s)) ν) P ∧
        Indep (MeasurableSpace.comap (jumpDiffusionPeriod W N J s t) inferInstance) (𝓖 s) P := by
    -- the data of the period, when the past has `n` jumps
    set Y : ℕ → Ω → ℝ × ℕ × (ℕ → ℝ) := fun n ω ↦
      ((W t ω - W s ω) / √(t - s : ℝ≥0), N t ω - N s ω, fun i ↦ J (n + i) ω)
    have hYm (n : ℕ) : Measurable (Y n) :=
      (((hWm t).sub (hWm s)).div_const _).prodMk (((hN.measurable t).sub (hN.measurable s)).prodMk
        (Measurable.of_eval fun i ↦ hJm (n + i)))
    -- the past, when it has `n` jumps
    set ℋ : ℕ → MeasurableSpace Ω := fun n ↦
      Filtration.natural W (fun t ↦ (hWm t).stronglyMeasurable) s ⊔
        (hN.filtration s ⊔ ⨆ i ∈ Iio n, MeasurableSpace.comap (J i) inferInstance)
    have hWle (n : ℕ) : Filtration.natural W (fun t ↦ (hWm t).stronglyMeasurable) s ≤ ℋ n :=
      le_sup_left
    have hNle (n : ℕ) : hN.filtration s ≤ ℋ n := le_sup_left.trans le_sup_right
    have hJle (n : ℕ) : ⨆ i ∈ Iio n, MeasurableSpace.comap (J i) inferInstance ≤ ℋ n :=
      le_sup_right.trans le_sup_right
    refine hasLaw_and_indep_of_random_index (𝓖.le s) (K := N s) (Y := Y) (ℋ := ℋ) ?_
      (fun n A hA ↦ ?_) hYm (fun n ↦ ?_) fun n ↦ ?_
    · exact (measurable_fst.comp measurable_snd).comp (had s)
    · -- on `N_s = n` the past reads only the first `n` jump sizes
      set J' : ℕ → Ω → ℝ := fun i ω ↦ if i < n then J i ω else 0
      have hJ' (i : ℕ) : Measurable[ℋ n] (J' i) := by
        by_cases hi : i < n
        · simp only [J', hi, ite_true]
          exact (comap_measurable (J i)).mono
            (le_trans (le_iSup₂_of_le i hi le_rfl) (hJle n)) le_rfl
        · simp only [J', hi, ite_false]
          exact measurable_const
      have h1 (u : Iic s) : Measurable[ℋ n] (jumpDiffusionPast W N J' u) := by
        refine measurable_jumpDiffusionPast ?_ ?_ hJ'
        · exact (hW'.stronglyAdapted u).measurable.mono
            (le_trans (Filtration.mono _ u.2) (hWle n)) le_rfl
        · exact (hN.measurable_filtration u.2).mono (hNle n) le_rfl
      rw [Filtration.natural_eq_comap] at hA
      obtain ⟨C, hC, rfl⟩ := hA
      have h2 : (fun ω (u : Iic s) ↦ jumpDiffusionPast W N J u ω) ⁻¹' C ∩ N s ⁻¹' {n}
          = (fun ω (u : Iic s) ↦ jumpDiffusionPast W N J' u ω) ⁻¹' C ∩ N s ⁻¹' {n} := by
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
        refine and_congr_left fun hω ↦ ?_
        have h3 : (fun u : Iic s ↦ jumpDiffusionPast W N J u ω)
            = fun u : Iic s ↦ jumpDiffusionPast W N J' u ω := by
          ext1 u
          refine congrArg (Prod.mk _) (congrArg (Prod.mk _) (funext fun i ↦ ?_))
          by_cases hi : i < N u ω
          · simp only [J', hi, ite_true, hi.trans_le ((hN.mono ω u.2).trans_eq hω)]
          · simp only [hi, ite_false]
        rw [h3]
      rw [h2]
      have h3 : Measurable[ℋ n] fun ω (u : Iic s) ↦ jumpDiffusionPast W N J' u ω :=
        @Measurable.of_eval _ _ _ (ℋ n) _ _ h1
      exact @MeasurableSet.inter _ (ℋ n) _ _ (h3 hC)
        (((hN.measurable_filtration le_rfl).mono (hNle n) le_rfl) (measurableSet_singleton n))
    · -- the law
      have h1 : HasLaw (fun ω ↦ (W t ω - W s ω) / √(t - s : ℝ≥0)) (gaussianReal 0 1) P := by
        have h := gaussianReal_div_const (hasLaw_increment hW hst.le) √(t - s : ℝ≥0)
        convert h using 1
        rw [zero_div]
        congr 1
        ext
        simp [Real.sq_sqrt, (tsub_pos_of_lt hst).ne']
      have h2 : HasLaw (fun ω ↦ N t ω - N s ω) (poissonMeasure (Λ * (t - s))) P :=
        ⟨((hN.measurable t).sub (hN.measurable s)).aemeasurable, hN.map_increment hst.le⟩
      have h3 : HasLaw (fun ω i ↦ J (n + i) ω) (Measure.infinitePi fun _ : ℕ ↦ ν) P := by
        refine ⟨(Measurable.of_eval fun i ↦ hJm (n + i)).aemeasurable, ?_⟩
        rw [(iIndepFun_iff_map_fun_eq_infinitePi_map fun i ↦ hJm (n + i)).1
          (hJ.precomp (add_right_injective n))]
        exact congrArg _ (funext fun i ↦ (hν (n + i)).map_eq)
      have h4 : IndepFun (fun ω ↦ N t ω - N s ω) (fun ω i ↦ J (n + i) ω) P :=
        hNJ.comp (φ := fun f : ℝ≥0 → ℕ ↦ f t - f s) (ψ := fun (f : ℕ → ℝ) i ↦ f (n + i))
          (by fun_prop) (by fun_prop)
      exact (hWNJ.comp (φ := fun f : ℝ≥0 → ℝ ↦ (f t - f s) / √(t - s : ℝ≥0))
        (ψ := fun f : (ℝ≥0 → ℕ) × (ℕ → ℝ) ↦ (f.1 t - f.1 s, fun i ↦ f.2 (n + i)))
        (by fun_prop) (by fun_prop)).hasLaw_prod h1 (h4.hasLaw_prod h2 h3)
    · -- each of the three has a future independent of its past
      set aW := MeasurableSpace.comap (fun ω ↦ W t ω - W s ω) inferInstance
      set aN := MeasurableSpace.comap (fun ω ↦ N t ω - N s ω) inferInstance
      set aJ := ⨆ i ∈ Ici n, MeasurableSpace.comap (J i) inferInstance
      have hJi : iIndep (fun i ↦ MeasurableSpace.comap (J i) inferInstance) P :=
        (iIndepFun_iff_iIndep _ _ _).1 hJ
      have hJn := indep_iSup_of_disjoint (fun i ↦ (hJm i).comap_le) hJi
        (S := Ici n) (T := Iio n) (disjoint_left.2 fun i (hi : n ≤ i) hi' ↦ hi.not_gt hi')
      have hJp (i : ℕ) : MeasurableSpace.comap (J i) inferInstance
          ≤ MeasurableSpace.comap (fun ω i ↦ J i ω) inferInstance :=
        ((measurable_pi_apply i).comp (comap_measurable fun ω i ↦ J i ω)).comap_le
      have hNp (r : ℝ≥0) :
          Measurable[MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance] (N r) :=
        (measurable_pi_apply r).comp (comap_measurable fun ω t ↦ N t ω)
      have hWp (r : ℝ≥0) :
          Measurable[MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance] (W r) :=
        (measurable_pi_apply r).comp (comap_measurable fun ω t ↦ W t ω)
      have hNs : hN.filtration s ≤ MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance :=
        iSup₂_le fun r _ ↦ ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp (hNp r)).comap_le
      have hWs : Filtration.natural W (fun t ↦ (hWm t).stronglyMeasurable) s
          ≤ MeasurableSpace.comap (fun ω t ↦ W t ω) inferInstance :=
        iSup₂_le fun r _ ↦ (hWp r).comap_le
      have h1 : Indep (aN ⊔ aJ)
          (hN.filtration s ⊔ ⨆ i ∈ Iio n, MeasurableSpace.comap (J i) inferInstance) P := by
        refine indep_sup_sup_of_indep ((hN.measurable t).sub (hN.measurable s)).comap_le
          (iSup₂_le fun i _ ↦ (hJm i).comap_le) (hN.filtration.le s)
          (iSup₂_le fun i _ ↦ (hJm i).comap_le) (hN.indep_increment hst.le) hJn ?_
        exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hNJ (sup_le
          (iSup₂_le fun i _ ↦ hJp i) (iSup₂_le fun i _ ↦ hJp i))) (sup_le
          ((hNp t).sub (hNp s)).comap_le hNs)
      have h2 : Indep (aW ⊔ (aN ⊔ aJ)) (ℋ n) P := by
        refine indep_sup_sup_of_indep ((hWm t).sub (hWm s)).comap_le
          (sup_le ((hN.measurable t).sub (hN.measurable s)).comap_le
            (iSup₂_le fun i _ ↦ (hJm i).comap_le)) (Filtration.le _ s)
          (sup_le (hN.filtration.le s) (iSup₂_le fun i _ ↦ (hJm i).comap_le))
          (hW'.indep s t hst.le) h1 ?_
        set p : Ω → (ℝ≥0 → ℕ) × (ℕ → ℝ) := fun ω ↦ (fun t ↦ N t ω, fun i ↦ J i ω)
        have hle1 : MeasurableSpace.comap (fun ω t ↦ N t ω) inferInstance
            ≤ MeasurableSpace.comap p inferInstance :=
          (measurable_fst.comp (comap_measurable p)).comap_le
        have hle2 : MeasurableSpace.comap (fun ω i ↦ J i ω) inferInstance
            ≤ MeasurableSpace.comap p inferInstance :=
          (measurable_snd.comp (comap_measurable p)).comap_le
        refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hWNJ (sup_le (sup_le ?_ ?_)
          (sup_le ?_ ?_))) (sup_le ((hWp t).sub (hWp s)).comap_le hWs)
        · exact ((hNp t).sub (hNp s)).comap_le.trans hle1
        · exact iSup₂_le fun i _ ↦ (hJp i).trans hle2
        · exact hNs.trans hle1
        · exact iSup₂_le fun i _ ↦ (hJp i).trans hle2
      refine indep_of_indep_of_le_left h2 (Measurable.comap_le ?_)
      refine (((comap_measurable _).mono le_sup_left le_rfl).div_const _).prodMk
        (((comap_measurable _).mono (le_sup_left.trans le_sup_right) le_rfl).prodMk
        (@Measurable.of_eval _ _ _ (aW ⊔ (aN ⊔ aJ)) _ _ fun i ↦
          (comap_measurable (J (n + i))).mono ?_ le_rfl))
      exact le_trans (le_iSup₂_of_le (n + i) (Nat.le_add_right n i) le_rfl)
        (le_sup_right.trans le_sup_right)
  refine ⟨⟨hW, fun t ↦ ?_, fun s t hst ↦ ?_⟩, hWc, hN, had, fun s t hst ↦ (key hst).2,
    fun s t hst ↦ (key hst).1⟩
  · exact (measurable_fst.comp (had t)).stronglyMeasurable
  · obtain rfl | hst := hst.eq_or_lt
    · rw [sub_self]
      exact indep_of_indep_of_le_left (indep_bot_left _) (MeasurableSpace.comap_const _).le
    · have h1 : W t - W s = (fun p : ℝ × ℕ × (ℕ → ℝ) ↦ √((t - s : ℝ≥0) : ℝ) * p.1)
          ∘ jumpDiffusionPeriod W N J s t := by
        ext ω
        exact (mul_div_cancel₀ _
          (Real.sqrt_pos.2 (NNReal.coe_pos.2 (tsub_pos_of_lt hst))).ne').symm
      rw [h1, ← MeasurableSpace.comap_comp]
      exact indep_of_indep_of_le_left (key hst).2
        (MeasurableSpace.comap_mono (measurable_const.mul measurable_fst).comap_le)

end JumpDiffusionDrivers

/-- **A jump-diffusion with paths exists**, for every jump rate `Λ` and every law `ν` of the
log-jump sizes: a probability space with a complete filtration and drivers for it. For every drift
and volatility the log-price is then a `JumpDiffusionProcess`
(`JumpDiffusionDrivers.jumpDiffusionProcess`) with càdlàg paths
(`exists_isIntegralOperator_jumpDiffusion`). The process of `exists_jumpDiffusionProcess` has the
same increments, without a statement about its paths. -/
theorem exists_jumpDiffusionDrivers (Λ : ℝ≥0) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (𝓕 : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ) (J : ℕ → Ω → ℝ),
      IsProbabilityMeasure P ∧ 𝓕.IsComplete P ∧ JumpDiffusionDrivers P 𝓕 W N J Λ ν := by
  obtain ⟨P₂, N₀, hP₂, hN₀⟩ := exists_isPoissonProcess Λ
  -- the completion of the product of the three laws
  set Q : Measure ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ)) :=
    gaussianLimit.prod (P₂.prod (Measure.infinitePi fun _ ↦ ν))
  set P := Q.completion
  have hP : IsProbabilityMeasure P := ⟨measure_univ (μ := Q)⟩
  set φ : NullMeasurableSpace ((ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ)) Q
    → (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ) × (ℕ → ℝ) := id
  have hφ : MeasurePreserving φ P Q := by
    have hm : Measurable φ := fun s hs ↦ hs.nullMeasurableSet
    exact ⟨hm, Measure.ext fun s hs ↦ Measure.map_apply hm hs⟩
  have hφ1 : MeasurePreserving (fun ω ↦ (φ ω).1) P gaussianLimit := measurePreserving_fst.comp hφ
  have hφ2 : MeasurePreserving (fun ω ↦ (φ ω).2) P (P₂.prod (Measure.infinitePi fun _ ↦ ν)) :=
    measurePreserving_snd.comp hφ
  have hφ3 : MeasurePreserving (fun ω ↦ (φ ω).2.1) P P₂ := measurePreserving_fst.comp hφ2
  have hφ4 : MeasurePreserving (fun ω ↦ (φ ω).2.2) P (Measure.infinitePi fun _ ↦ ν) :=
    measurePreserving_snd.comp hφ2
  have hJ (i : ℕ) : HasLaw (fun ω ↦ (φ ω).2.2 i) ν P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).comp hφ4).hasLaw
  have hJm (i : ℕ) : Measurable fun ω ↦ (φ ω).2.2 i := (measurable_pi_apply i).comp hφ4.measurable
  have h := JumpDiffusionDrivers.of_indepFun (P := P) (ν := ν) (W := fun t ω ↦ brownian t (φ ω).1)
    (N := fun t ω ↦ N₀ t (φ ω).2.1) (J := fun i ω ↦ (φ ω).2.2 i)
    ⟨fun I ↦ (isBrownianReal_brownian.hasLaw I).comp hφ1.hasLaw⟩
    (fun t ↦ (measurable_brownian t).comp hφ1.measurable) (fun ω ↦ continuous_brownian _)
    (hN₀.comp_measurePreserving hφ3) hJm ?_ hJ ?_ ?_
  · exact ⟨_, _, P, _, _, _, _, hP, ItoLocalMartingale.isComplete_nullAugmentation _,
      h.nullAugmentation⟩
  · rw [iIndepFun_iff_map_fun_eq_infinitePi_map hJm]
    exact hφ4.map_eq.trans (congrArg _ (funext fun i ↦ (hJ i).map_eq.symm))
  · exact ((indepFun_iff_hasLaw_prodMk_prod hφ1.hasLaw hφ2.hasLaw).2 hφ.hasLaw).comp
      (φ := fun f t ↦ brownian t f) (ψ := fun p ↦ (fun t ↦ N₀ t p.1, p.2))
      (Measurable.of_eval measurable_brownian)
      ((Measurable.of_eval fun t ↦ (hN₀.measurable t).comp measurable_fst).prodMk measurable_snd)
  · exact ((indepFun_iff_hasLaw_prodMk_prod hφ3.hasLaw hφ4.hasLaw).2 hφ2.hasLaw).comp
      (φ := fun f t ↦ N₀ t f) (ψ := id) (Measurable.of_eval hN₀.measurable) measurable_id

/-! ### Compound Poisson processes -/

/-- **A compound Poisson process is a jump-diffusion without drift and diffusion.** Let `N` be a
Poisson process of rate `Λ` and let the independent sizes `J_0, J_1, …` of law `ν` be independent of
`N`. Then `∑_{i < N_t} J_i` is a `JumpDiffusionProcess` with `b = σ = 0` for its own filtration. The
increments have the law and the independence which they have next to a Brownian motion on a product
space. -/
theorem IsPoissonProcess.jumpDiffusionProcess_compoundSum [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] (hN : IsPoissonProcess N Λ P) (hJm : ∀ i, Measurable (J i))
    (hJ : iIndepFun J P) (hν : ∀ i, HasLaw (J i) ν P)
    (hNJ : IndepFun (fun ω t ↦ N t ω) (fun ω i ↦ J i ω) P) :
    JumpDiffusionProcess P (Filtration.natural (fun t ↦ compoundSum (N t) J) fun t ↦
      (measurable_compoundSum (hN.measurable t) hJm).stronglyMeasurable)
      (fun t ↦ compoundSum (N t) J) 0 0 Λ ν := by
  have hSm (t : ℝ≥0) := measurable_compoundSum (hN.measurable t) hJm
  -- a Brownian motion on a product space
  set Q := P.prod gaussianLimit
  have h1 : MeasurePreserving Prod.fst Q P := measurePreserving_fst
  have h2 : MeasurePreserving Prod.snd Q gaussianLimit := measurePreserving_snd
  have hd := JumpDiffusionDrivers.of_indepFun (P := Q) (ν := ν) (W := fun t p ↦ brownian t p.2)
    (N := fun t p ↦ N t p.1) (J := fun i p ↦ J i p.1)
    ⟨fun I ↦ (isBrownianReal_brownian.hasLaw I).comp h2.hasLaw⟩
    (fun t ↦ (measurable_brownian t).comp h2.measurable) (fun ω ↦ continuous_brownian _)
    (hN.comp_measurePreserving h1) (fun i ↦ (hJm i).comp h1.measurable) ?_
    (fun i ↦ (hν i).comp h1.hasLaw) ?_ ?_
  · have h := hd.jumpDiffusionProcess 0 0
    simp only [zero_mul, zero_add] at h
    refine .of_hasIndepIncrements hSm (funext fun ω ↦ by simp [compoundSum, hN.zero])
      (fun n t ht ↦ ?_) fun s t hst ↦ ?_
    · have h3 := h.hasIndepIncrements n t ht
      rw [← h1.map_eq]
      exact (iIndepFun_map_iff h1.measurable fun i ↦ (hSm _).sub (hSm _)).2 h3
    · have h3 : Measurable fun ω ↦ compoundSum (N t) J ω - compoundSum (N s) J ω :=
        (hSm t).sub (hSm s)
      refine ⟨h3.aemeasurable, ?_⟩
      rw [← h1.map_eq, Measure.map_map h3 h1.measurable]
      exact (h.law s t hst).map_eq
  · exact (iIndepFun_map_iff h1.measurable hJm).1 (h1.map_eq.symm ▸ hJ)
  · exact (indepFun_prod (X := fun ω ↦ (fun t ↦ N t ω, fun i ↦ J i ω)) (Y := fun w t ↦ brownian t w)
      ((Measurable.of_eval hN.measurable).prodMk (Measurable.of_eval hJm))
      (Measurable.of_eval measurable_brownian)).symm
  · rw [indepFun_iff_measure_inter_preimage_eq_mul] at hNJ ⊢
    intro A B hA hB
    have hA' : MeasurableSet ((fun ω t ↦ N t ω) ⁻¹' A) := Measurable.of_eval hN.measurable hA
    have hB' : MeasurableSet ((fun ω i ↦ J i ω) ⁻¹' B) := Measurable.of_eval hJm hB
    have h3 := hNJ A B hA hB
    rwa [← h1.measure_preimage hA'.nullMeasurableSet, ← h1.measure_preimage hB'.nullMeasurableSet,
      ← h1.measure_preimage (hA'.inter hB').nullMeasurableSet] at h3

variable {X S : ℝ≥0 → Ω → ℝ} {I : (ℝ≥0 × Ω → ℝ) → ℝ≥0 → Ω → ℝ} {U : ℕ → Ω → ℝ}

/-! ### The price of a jump-diffusion -/

/-- The compound sums `∑_{i < N_t} U_i` along a Poisson process are a process of finite variation,
if they are adapted. -/
theorem isCadlagFiniteVariation_compoundSum (hN : IsPoissonProcess N Λ P)
    (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U) :
    IsCadlagFiniteVariation 𝓕 fun t ↦ compoundSum (N t) U :=
  have hV (ω : Ω) := hasSum_jump_compoundSum (hN.mono ω) (hN.rightCont ω) (U := U) rfl
  ⟨hU, fun ω ↦ (hV ω).1, fun ω ↦ by simp [compoundSum, hN.zero],
    fun ω ↦ locallyBoundedVariationOn_of_hasSum
      (w := fun s ↦ compoundSum (N s) U ω - leftProcess (fun t ↦ compoundSum (N t) U) (s, ω))
      (hV ω).2⟩

/-- `b t + σ W_t + ∑_{i < N_t} U_i` is an integrator, for every filtration: a Brownian motion `W` of
the filtration with continuous paths, a Poisson process `N`, adapted compound sums and a probability
measure. -/
theorem isIntegrator_jumpDiffusion [IsProbabilityMeasure P] (hW : IsFilteredPreBrownian W 𝓕 P)
    (hWc : ∀ ω, Continuous (W · ω)) (hN : IsPoissonProcess N Λ P)
    (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U) (b σ : ℝ) :
    IsIntegrator 𝓕 P fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) U ω :=
  (isIntegrator_drift_brownian hW hWc b σ).add
    (isCadlagFiniteVariation_compoundSum hN hU).isIntegrator

/-- **The driving process of a jump-diffusion has an integral.** Let `P` be a probability measure,
`𝓕` complete, `W` a Brownian motion of `𝓕` with continuous paths, `N` a Poisson process, and let the
compound sums `∑_{i < N_t} U_i` be adapted. Then `X_t = b t + σ W_t + ∑_{i < N_t} U_i` is adapted
and càdlàg and has an integral operator. -/
theorem exists_isIntegralOperator_jumpDiffusion [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hN : IsPoissonProcess N Λ P) (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) U ω) :
    StronglyAdapted 𝓕 X ∧ (∀ ω, IsCadlag (X · ω)) ∧ ∃ I, IsIntegralOperator 𝓕 P X I := by
  have h := isIntegrator_jumpDiffusion hW hWc hN hU b σ
  exact hX ▸ ⟨h.adapted, h.cadlag, h.exists_isIntegralOperator⟩

/-- **The stochastic exponential of the driving process of a jump-diffusion.** Let `P` be a
probability measure, `𝓕` complete, `W` a Brownian motion of `𝓕` with continuous paths, `N` a Poisson
process, and let the compound sums `∑_{i < N_t} U_i` be adapted. For
`X_t = b t + σ W_t + ∑_{i < N_t} U_i`, almost surely for all `t`,
`ℰ(X)_t = exp ((b - σ² / 2) t + σ W_t) ∏_{i < N_t} (1 + U_i)`. The values `U_i ≤ -1` are allowed;
at a jump `U_i = -1` the process falls to `0`. -/
theorem stochasticExp_jumpDiffusion_ae_eq [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hN : IsPoissonProcess N Λ P) (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) U ω)
    (hI : IsIntegralOperator 𝓕 P X I) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, stochasticExp I X t ω
      = Real.exp ((b - σ ^ 2 / 2) * t + σ * W t ω) * ∏ i ∈ Finset.range (N t ω), (1 + U i ω) := by
  have hYa : StronglyAdapted 𝓕 fun (t : ℝ≥0) ω ↦ b * t + σ * W t ω := fun t ↦
    stronglyMeasurable_const.add ((hW.stronglyAdapted t).const_mul σ)
  have hYc (ω : Ω) : Continuous fun t : ℝ≥0 ↦ b * t + σ * W t ω := by
    have := hWc ω
    fun_prop
  have hV (ω : Ω) := hasSum_jump_compoundSum (hN.mono ω) (hN.rightCont ω) (U := U) rfl
  obtain ⟨⟨J, hJ⟩, hJc⟩ := isIntegralOperator_drift_brownian hW hWc (b := b) (σ := σ) rfl
  have hX' : X = (fun (t : ℝ≥0) ω ↦ b * t + σ * W t ω) + fun t ↦ compoundSum (N t) U := hX
  subst hX'
  filter_upwards [stochasticExp_add_ae_eq hI hJ hYa hYc hU (fun ω ↦ (hV ω).1)
    (.of_forall fun ω ↦ (hV ω).2), hJc J hJ, hN.ae_le_leftLim_add_one, hW.eval_zero_ae_eq_zero]
    with ω h1 h2 h3 h4 t
  rw [h1 t, h2 t, tprod_one_add_jump_compoundSum (hN.mono ω) (hN.rightCont ω) h3 rfl t, hN.zero,
    ← Finset.range_eq_Ico, h4, NNReal.coe_zero]
  congr 2
  ring

/-- **The price of a jump-diffusion solves `dS = S₋ dX`.** Let `P` be a probability measure, `𝓕`
complete, `W` a Brownian motion of `𝓕` with continuous paths, `N` a Poisson process, and let the
compound sums `∑_{i < N_t} U_i` of the relative jumps be adapted. Put
`X_t = b t + σ W_t + ∑_{i < N_t} U_i`, with any integral operator `I`. Then the price
`S_t = s₀ exp ((b - σ² / 2) t + σ W_t) ∏_{i < N_t} (1 + U_i)` is adapted and càdlàg, and
`S_t = s₀ + ∫₀ᵗ S₋ dX` for all `t`, almost surely. -/
theorem jumpDiffusion_ae_eq_add_integral [IsProbabilityMeasure P] [𝓕.IsComplete P]
    (hW : IsFilteredPreBrownian W 𝓕 P) (hWc : ∀ ω, Continuous (W · ω))
    (hN : IsPoissonProcess N Λ P) (hU : StronglyAdapted 𝓕 fun t ↦ compoundSum (N t) U)
    {b σ s₀ : ℝ} (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) U ω)
    (hI : IsIntegralOperator 𝓕 P X I) (hS : S = fun (t : ℝ≥0) ω ↦ s₀
      * (Real.exp ((b - σ ^ 2 / 2) * t + σ * W t ω) * ∏ i ∈ Finset.range (N t ω), (1 + U i ω))) :
    StronglyAdapted 𝓕 S ∧ (∀ ω, IsCadlag (S · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t, S t ω = s₀ + I (leftProcess S) t ω := by
  obtain ⟨hXa, hXc, -⟩ := exists_isIntegralOperator_jumpDiffusion hW hWc hN hU hX
  have hE := stochasticExp_jumpDiffusion_ae_eq hW hWc hN hU hX hI
  have hS' : ∀ᵐ ω ∂P, ∀ t, S t ω = s₀ * stochasticExp I X t ω :=
    hE.mono fun ω h t ↦ by rw [h t, hS]
  have hSa : StronglyAdapted 𝓕 S := fun t ↦ by
    have h1 := ((stronglyAdapted_stochasticExp hI hXa hXc t).const_mul s₀).measurable
    let : MeasurableSpace Ω := 𝓕 t
    refine Measurable.stronglyMeasurable fun T hT ↦ ?_
    have h2 : S t =ᵐ[P] fun ω ↦ s₀ * stochasticExp I X t ω := hS'.mono fun ω h ↦ h t
    exact Filtration.IsComplete.measurableSet_of_ae_eq (h1 hT) (h2.preimage T)
  have hSc (ω : Ω) : IsCadlag (S · ω) := by
    have h1 : Continuous fun t : ℝ≥0 ↦ Real.exp ((b - σ ^ 2 / 2) * t + σ * W t ω) := by
      have := hWc ω
      fun_prop
    have h2 := isCadlag_comp_nat (hN.mono ω) (hN.rightCont ω)
      fun k ↦ ∏ i ∈ Finset.range k, (1 + U i ω)
    rw [hS]
    exact (h1.isCadlag.mul h2).const_smul s₀
  refine ⟨hSa, hSc, ?_⟩
  have h0 : ∀ᵐ ω ∂P, S 0 ω = s₀ := by
    filter_upwards [hW.eval_zero_ae_eq_zero] with ω h
    simp [hS, h, hN.zero]
  filter_upwards [(eq_add_integral_iff_eq_mul_stochasticExp hI hXa hXc hSa hSc).2 <| by
    filter_upwards [hS', h0] with ω h1 h2 t
    rw [h2, h1 t], h0] with ω h1 h2 t
  rw [h1 t, h2]

/-! ### Merton's model -/

/-- The returns of the jump-diffusion model with rate `r`, volatility `σ` and rate `k` of the drift
correction: `X_t = (r - k) t + σ W_t + ∑_{i < N_t} (e^{J_i} - 1)`. A jump of the log-price by `J_i`
is a relative jump of the price by `e^{J_i} - 1`. -/
noncomputable def jumpDiffusionReturns (r σ k : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (r - k) * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ Real.exp (J i ω) - 1) ω

/-- The price of the jump-diffusion model as a process:
`S_t = S₀ exp ((r - σ² / 2) t - k t + σ W_t + ∑_{i < N_t} J_i)`. Merton's model takes
`k = Λ (𝔼[e^J] - 1)`. -/
noncomputable def jumpDiffusionPrice (S₀ r σ k : ℝ) (W : ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℕ)
    (J : ℕ → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  S₀ * Real.exp ((r - σ ^ 2 / 2) * t - k * t + σ * W t ω + compoundSum (N t) J ω)

namespace JumpDiffusionDrivers

/-- The returns of the jump-diffusion model are an integrator. The filtration need not be
complete. -/
theorem isIntegrator_returns (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) (r σ k : ℝ) :
    IsIntegrator 𝓕 P (jumpDiffusionReturns r σ k W N J) :=
  have := h.isProbabilityMeasure
  isIntegrator_jumpDiffusion h.brownian h.continuous h.poisson
    (h.stronglyAdapted_compoundSum (f := fun x ↦ Real.exp x - 1) (by fun_prop)) (r - k) σ

/-- **The price of the jump-diffusion model solves `dS = S₋ dX`.** Let `W`, `N` and `J` be drivers
for a filtration which is complete for `P`. Let `X` be the returns `jumpDiffusionReturns` and `S`
the price `jumpDiffusionPrice`, with any numbers `S₀`, `r`, `σ` and `k`. The returns have an
integral operator. For each of these operators, `S_t = S₀ + ∫₀ᵗ S₋ dX` for all `t`, almost surely.
The price is adapted and càdlàg, so the left limits `S₋` are predictable and locally bounded
(`isLocallyBounded_leftProcess`). -/
theorem jumpDiffusionPrice_ae_eq_add_integral [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) (S₀ r σ k : ℝ) :
    StronglyAdapted 𝓕 (jumpDiffusionPrice S₀ r σ k W N J) ∧
      (∀ ω, IsCadlag (jumpDiffusionPrice S₀ r σ k W N J · ω)) ∧
      (∃ I, IsIntegralOperator 𝓕 P (jumpDiffusionReturns r σ k W N J) I) ∧
      ∀ I, IsIntegralOperator 𝓕 P (jumpDiffusionReturns r σ k W N J) I →
        ∀ᵐ ω ∂P, ∀ t, jumpDiffusionPrice S₀ r σ k W N J t ω
          = S₀ + I (leftProcess (jumpDiffusionPrice S₀ r σ k W N J)) t ω := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hU := h.stronglyAdapted_compoundSum (f := fun x ↦ Real.exp x - 1) (by fun_prop)
  have hS : jumpDiffusionPrice S₀ r σ k W N J = fun (t : ℝ≥0) ω ↦ S₀
      * (Real.exp ((r - k - σ ^ 2 / 2) * t + σ * W t ω)
        * ∏ i ∈ Finset.range (N t ω), (1 + (Real.exp (J i ω) - 1))) := by
    ext t ω
    simp only [jumpDiffusionPrice, add_sub_cancel, ← Real.exp_sum, ← Real.exp_add, compoundSum]
    congr 2
    ring
  obtain ⟨-, -, I, hI⟩ := exists_isIntegralOperator_jumpDiffusion h.brownian h.continuous h.poisson
    hU (X := jumpDiffusionReturns r σ k W N J) rfl
  have key {I} (hI : IsIntegralOperator 𝓕 P (jumpDiffusionReturns r σ k W N J) I) :=
    jumpDiffusion_ae_eq_add_integral h.brownian h.continuous h.poisson hU rfl hI hS
  exact ⟨(key hI).1, (key hI).2.1, ⟨I, hI⟩, fun _ hI' ↦ (key hI').2.2⟩

/-- **The price at a date is the terminal price of the one-date model**: almost surely, for all `t`,
`S_t` is `jumpDiffusionTerminal` at the maturity `t` for the normal sample `W_t / √t`, the count
`N_t`, the jumps `J` and the drift correction `k t`. For `t > 0` these inputs satisfy
`JumpDiffusionHyp` (`JumpDiffusionDrivers.jumpDiffusionHyp`). -/
theorem jumpDiffusionPrice_ae_eq_terminal (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    (S₀ r σ k : ℝ) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, jumpDiffusionPrice S₀ r σ k W N J t ω
      = jumpDiffusionTerminal S₀ r σ t (k * t) (W t ω / √t) (N t ω) (J · ω) := by
  filter_upwards [h.brownian.eval_zero_ae_eq_zero] with ω h0 t
  have h1 : √(t : ℝ) * (W t ω / √t) = W t ω := by
    rcases eq_zero_or_pos t with rfl | ht
    · simp [h0]
    · exact mul_div_cancel₀ _ (Real.sqrt_pos.2 ht).ne'
  simp only [jumpDiffusionPrice, jumpDiffusionTerminal, compoundSum, mul_assoc σ, h1]

/-- **The discounted price is a martingale exactly for the compensated drift.** Let `e^J` be
integrable and `S₀ ≠ 0`. Then `e^{-r t} S_t` is a martingale of the filtration of the drivers if and
only if `k = Λ (𝔼[e^J] - 1)`. A martingale is integrable at each time, so in this case the price
is integrable with mean `S₀ e^{r t}`. -/
theorem martingale_jumpDiffusionPrice_iff (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    [IsProbabilityMeasure ν] (hν : Integrable Real.exp ν) {S₀ : ℝ} (hS₀ : S₀ ≠ 0) (r σ k : ℝ) :
    Martingale (fun (t : ℝ≥0) ω ↦ Real.exp (-r * t) * jumpDiffusionPrice S₀ r σ k W N J t ω) 𝓕 P
      ↔ k = Λ * (∫ x, Real.exp x ∂ν - 1) := by
  have h1 := (h.jumpDiffusionProcess (r - σ ^ 2 / 2 - k) σ).martingale_iff hν hS₀ r
  rw [sub_right_inj] at h1
  rw [← h1]
  refine iff_of_eq (congrArg (Martingale · 𝓕 P) (funext₂ fun t ω ↦ ?_))
  simp only [jumpDiffusionPrice, sub_mul]

/-! ### Ruin at a jump -/

/-- The number of jumps up to `T` whose size is in the measurable set `A` is measurable. -/
private lemma aemeasurable_marksIn (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    [IsProbabilityMeasure ν] {A : Set ℝ} (hA : MeasurableSet A) (T : ℝ≥0) :
    AEMeasurable (fun ω ↦ PoissonThinning.marksIn J A (N T ω) ω) P :=
  (PoissonThinning.measurable_marksIn_uncurry hA).comp_aemeasurable
    ((h.poisson.measurable T).aemeasurable.prodMk (h.jumpDiffusionHyp one_pos).1.aemeasurable_jumps)

/-- No jump up to `T` has its size in `A` if and only if the number of these jumps is `0`. -/
private lemma setOf_forall_lt_notMem (A : Set ℝ) (T : ℝ≥0) : {ω | ∀ i < N T ω, J i ω ∉ A}
    = (fun ω ↦ PoissonThinning.marksIn J A (N T ω) ω) ⁻¹' {0} := by
  ext ω
  simp [PoissonThinning.marksIn, Finset.filter_eq_empty_iff]

/-- With probability `e^{-Λ T ν(A)}` no jump up to `T` has its size in the measurable set `A`: the
number of these jumps is a Poisson count of mean `Λ T ν(A)`
(`JumpDiffusionHyp.jumpCounts_split`). -/
theorem measure_forall_lt_notMem (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) [IsProbabilityMeasure ν]
    {A : Set ℝ} (hA : MeasurableSet A) (T : ℝ≥0) :
    P {ω | ∀ i < N T ω, J i ω ∉ A} = ENNReal.ofReal (Real.exp (-(Λ * T * ν.real A))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  rcases eq_zero_or_pos T with rfl | hT
  · simp [h.poisson.zero]
  obtain ⟨h1, h2⟩ := h.jumpDiffusionHyp hT
  have h3 := (h1.jumpCounts_split hA).1
  have h4 : P (J 0 ⁻¹' A) = ν A := h2.map_eq ▸ (Measure.map_apply_of_aemeasurable
    h2.aemeasurable hA).symm
  rw [setOf_forall_lt_notMem, ← Measure.map_apply_of_aemeasurable (h.aemeasurable_marksIn hA T)
    (measurableSet_singleton 0), h3, h4, poissonMeasure_singleton]
  simp only [NNReal.coe_mul, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one,
    ENNReal.coe_toNNReal_eq_toReal, measureReal_def]
  ring_nf

/-- **What ruins a position.** Let `W`, `N` and `J` be drivers for a complete filtration, and let
`X_t = b t + σ W_t + ∑_{i < N_t} f (J_i)` with a measurable `f` and an integral operator `I`. Almost
surely, for all `T`: `ℰ(X)` stays positive on `[0, T]` if and only if `f (J_i) > -1` for each jump
up to `T`. -/
theorem ae_forall_stochasticExp_pos_iff [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    {f : ℝ → ℝ} (hf : Measurable f) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ f (J i ω)) ω)
    (hI : IsIntegralOperator 𝓕 P X I) :
    ∀ᵐ ω ∂P, ∀ T, (∀ t ≤ T, 0 < stochasticExp I X t ω) ↔ ∀ i < N T ω, -1 < f (J i ω) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  filter_upwards [stochasticExp_jumpDiffusion_ae_eq h.brownian h.continuous h.poisson
    (h.stronglyAdapted_compoundSum hf) hX hI, h.poisson.ae_le_leftLim_add_one] with ω h1 h2 T
  refine ⟨fun h3 i hi ↦ ?_, fun h3 t ht ↦ ?_⟩
  · -- the value after the first `i + 1` jumps and the value after the first `i`
    have key {k : ℕ} (hk : k ≤ N T ω) : 0 < ∏ i ∈ Finset.range k, (1 + f (J i ω)) := by
      obtain ⟨t, ht, rfl⟩ := exists_le_eq_of_le_nat (h.poisson.mono ω) (h.poisson.rightCont ω) h2
        ((h.poisson.zero ω).trans_le (Nat.zero_le k)) hk
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).1 ((h1 t).symm ▸ h3 t ht)
    have h5 := key (Nat.succ_le_of_lt hi)
    rw [Finset.prod_range_succ, mul_pos_iff_of_pos_left (key hi.le)] at h5
    exact neg_lt_iff_pos_add'.2 h5
  · rw [h1 t]
    refine mul_pos (Real.exp_pos _) (Finset.prod_pos fun i hi ↦ neg_lt_iff_pos_add'.1 (h3 i ?_))
    exact (Finset.mem_range.1 hi).trans_le (h.poisson.mono ω ht)

/-- **The probability of survival.** Let `W`, `N` and `J` be drivers for a complete filtration, and
let `X_t = b t + σ W_t + ∑_{i < N_t} f (J_i)` with a measurable `f` and an integral operator `I`. A
position which earns the return `dX` on its value is worth `ℰ(X)` per unit of capital. It stays
positive on `[0, T]` with probability `e^{-Λ T ν{f ≤ -1}}`: it is ruined by the first jump whose
return `f (J_i)` is `-1` or less, and by nothing else (`ae_forall_stochasticExp_pos_iff`). -/
theorem measure_forall_stochasticExp_pos [𝓕.IsComplete P] (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν)
    [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Measurable f) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ f (J i ω)) ω)
    (hI : IsIntegralOperator 𝓕 P X I) (T : ℝ≥0) :
    P {ω | ∀ t ≤ T, 0 < stochasticExp I X t ω}
      = ENNReal.ofReal (Real.exp (-(Λ * T * ν.real {x | f x ≤ -1}))) := by
  rw [← h.measure_forall_lt_notMem (measurableSet_le hf measurable_const)]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [h.ae_forall_stochasticExp_pos_iff hf hX hI] with ω h1
  simpa using h1 T

/-- **The probability of ruin.** In the setting of `measure_forall_stochasticExp_pos` the value of
the position is `0` or less at some time in `[0, T]` with probability `1 - e^{-Λ T ν{f ≤ -1}}`. -/
theorem measure_exists_stochasticExp_nonpos [𝓕.IsComplete P]
    (h : JumpDiffusionDrivers P 𝓕 W N J Λ ν) [IsProbabilityMeasure ν] {f : ℝ → ℝ}
    (hf : Measurable f) {b σ : ℝ}
    (hX : X = fun t ω ↦ b * t + σ * W t ω + compoundSum (N t) (fun i ω ↦ f (J i ω)) ω)
    (hI : IsIntegralOperator 𝓕 P X I) (T : ℝ≥0) :
    P {ω | ∃ t ≤ T, stochasticExp I X t ω ≤ 0}
      = ENNReal.ofReal (1 - Real.exp (-(Λ * T * ν.real {x | f x ≤ -1}))) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hA : MeasurableSet {x | f x ≤ -1} := measurableSet_le hf measurable_const
  have h1 : NullMeasurableSet {ω | ∀ i < N T ω, J i ω ∉ {x | f x ≤ -1}} P := by
    rw [setOf_forall_lt_notMem]
    exact (h.aemeasurable_marksIn hA T).nullMeasurable (measurableSet_singleton 0)
  rw [ENNReal.ofReal_sub _ (Real.exp_pos _).le, ENNReal.ofReal_one,
    ← h.measure_forall_lt_notMem hA, ← prob_compl_eq_one_sub₀ h1]
  refine measure_congr (eventuallyEqSet_iff.2 ?_)
  filter_upwards [h.ae_forall_stochasticExp_pos_iff hf hX hI] with ω h2
  simpa using not_congr (h2 T)

end JumpDiffusionDrivers

end MathFinLib
