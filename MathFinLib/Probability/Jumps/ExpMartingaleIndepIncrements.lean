/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Martingale.Basic

/-!
# The exponential martingale of a process with independent increments

Let a real process `X` be adapted to a filtration `𝓕`, with each increment `X_t − X_s` (`s ≤ t`)
independent of `𝓕_s` and with exponential moment `𝔼[e^{X_t − X_s}] = e^{ψ(t) − ψ(s)}` for a
deterministic `ψ`, and with each `e^{X_t}` integrable. Then `t ↦ e^{X_t − ψ(t)}` is an
`𝓕`-martingale. The increment factor
`e^{ψ(s) − ψ(t)}·e^{X_t − X_s}` is independent of `𝓕_s`, so its conditional expectation is its
mean, `1` (`condExp_indep_eq`); the factor `e^{X_s − ψ(s)}` is known at time `s` and comes out of
the conditional expectation (`condExp_mul_of_stronglyMeasurable_left`).

For a Lévy process started at `0`, `ψ(t) = t·log 𝔼[e^{X_1}]` is linear in `t`. The Wald
martingale of Brownian motion is the case `αX`, `ψ(t) = α²t/2`, and is derived from this lemma
(`IsFilteredPreBrownian.waldExponential_isMartingale`,
`Probability/Brownian/BrownianMartingale.lean`);
`Models/Jumps/JumpDiffusionProcess.lean` applies it to the log-price of a jump-diffusion.

## Main results

* `condExp_exp_eq_of_indep_increment`: `𝔼[e^{X_t} | 𝓕_s] = e^{X_s}·𝔼[e^{X_t − X_s}]` for an
  increment independent of `𝓕_s`.
* `martingale_sub_of_indep_increments`: `t ↦ X_t − ψ(t)` is an `𝓕`-martingale when each increment is
  independent of the past with mean `ψ(t) − ψ(s)` and each `X_t` is integrable (the additive form).
* `martingale_exp_sub_of_indep_increments`: `t ↦ e^{X_t − ψ(t)}` is an `𝓕`-martingale when each
  increment is independent of the past with `𝔼[e^{X_t − X_s}] = e^{ψ(t) − ψ(s)}` and each
  `e^{X_t}` is integrable.
* `supermartingale_exp_of_indep_increments`: `t ↦ e^{X_t}` is an `𝓕`-supermartingale when each
  increment is independent of the past with `𝔼[e^{X_t − X_s}] ≤ 1` and each `e^{X_t}` is
  integrable.

## References

* [Cont and Tankov, *Financial Modelling with Jump Processes*][ContTankov2004]
* [Y. F. Saporito, *Stochastic Processes*][Saporito], Remark 5.1.6

## Tags

exponential martingale, Lévy process, independent increments, Wald martingale, jump-diffusion,
MSC 60G51, MSC 60G44
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] [Preorder ι]
  {𝓕 : Filtration ι mΩ} {X : ι → Ω → ℝ}

/-- **The conditional exponential moment of a later value.** If the increment `X_t − X_s` is
independent of `𝓕_s`, then `𝔼[e^{X_t} | 𝓕_s] = e^{X_s}·𝔼[e^{X_t − X_s}]`: the factor `e^{X_s}` is
known at time `s` and comes out, and the increment factor is replaced by its mean. -/
theorem condExp_exp_eq_of_indep_increment {s t : ι} (hX : StronglyAdapted 𝓕 X)
    (hindep : Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
    (hint : Integrable (fun ω ↦ Real.exp (X t ω)) P) :
    P[fun ω ↦ Real.exp (X t ω) | 𝓕 s]
      =ᵐ[P] fun ω ↦ Real.exp (X s ω) * ∫ ω', Real.exp (X t ω' - X s ω') ∂P := by
  have hD : Measurable fun ω ↦ X t ω - X s ω :=
    ((hX t).mono (𝓕.le t)).measurable.sub ((hX s).mono (𝓕.le s)).measurable
  have hsplit : (fun ω ↦ Real.exp (X t ω))
      = (fun ω ↦ Real.exp (X s ω)) * fun ω ↦ Real.exp (X t ω - X s ω) := by
    funext ω
    change Real.exp (X t ω) = Real.exp (X s ω) * Real.exp (X t ω - X s ω)
    rw [← Real.exp_add]
    congr 1
    ring
  -- the increment factor is integrable: `𝔼[e^{X_t}] = 𝔼[e^{X_s}]·𝔼[e^{X_t − X_s}]` is finite and
  -- both factors are positive
  have hD_int : Integrable (fun ω ↦ Real.exp (X t ω - X s ω)) P := by
    by_cases hP : P = 0
    · subst hP
      exact integrable_zero_measure
    have hA : Measurable[𝓕 s] fun ω ↦ ENNReal.ofReal (Real.exp (X s ω)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (hX s).measurable)
    have hB : Measurable[MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance]
        fun ω ↦ ENNReal.ofReal (Real.exp (X t ω - X s ω)) :=
      ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (Measurable.of_comap_le le_rfl))
    have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
      (μ := P) (𝓕.le s) hD.comap_le hindep.symm hA hB
    have heq : (fun ω ↦ ENNReal.ofReal (Real.exp (X s ω))
        * ENNReal.ofReal (Real.exp (X t ω - X s ω)))
        = fun ω ↦ ENNReal.ofReal (Real.exp (X t ω)) := by
      funext ω
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
      congr 2
      ring
    rw [heq] at hprod
    have hpos {u : Ω → ℝ} (hu : Measurable u) : ∫⁻ ω, ENNReal.ofReal (Real.exp (u ω)) ∂P ≠ 0 := by
      intro h
      have h0 := (lintegral_eq_zero_iff
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp hu))).1 h
      exact hP (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1
        (h0.mono fun ω hω ↦ (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hω)))
    have hD_fin : ∫⁻ ω, ENNReal.ofReal (Real.exp (X t ω - X s ω)) ∂P < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.1 (hprod.symm.trans_lt hint.lintegral_lt_top) with
        ⟨-, h⟩ | h | h
      · exact h
      · exact absurd h (hpos ((hX s).mono (𝓕.le s)).measurable)
      · exact absurd h (hpos hD)
    exact ⟨(Real.continuous_exp.measurable.comp hD).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).2 hD_fin⟩
  -- the increment factor is independent of `𝓕_s`: its conditional expectation is its mean
  have hD_cond : P[fun ω ↦ Real.exp (X t ω - X s ω) | 𝓕 s]
      =ᵐ[P] fun _ ↦ ∫ ω', Real.exp (X t ω' - X s ω') ∂P := by
    have hm : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance]
        fun ω ↦ Real.exp (X t ω - X s ω) :=
      (Real.continuous_exp.measurable.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    exact condExp_indep_eq hD.comap_le (𝓕.le s) hm hindep
  -- `e^{X_s}` is known at time `s` and comes out
  have hpull := condExp_mul_of_stronglyMeasurable_left
    (Real.continuous_exp.comp_stronglyMeasurable (hX s)) (by rw [← hsplit]; exact hint) hD_int
  rw [hsplit]
  filter_upwards [hpull, hD_cond] with ω h1 h2
  rw [h1, Pi.mul_apply, h2]

/-- **The exponential martingale of a process with independent increments.** If `X` is adapted
to `𝓕`, each increment `X_t − X_s` (`s ≤ t`) is independent of `𝓕_s` with
`𝔼[e^{X_t − X_s}] = e^{ψ(t) − ψ(s)}`, and each `e^{X_t}` is integrable, then `t ↦ e^{X_t − ψ(t)}`
is an `𝓕`-martingale: by `condExp_exp_eq_of_indep_increment`,
`𝔼[e^{X_t − ψ(t)} | 𝓕_s] = e^{−ψ(t)}e^{X_s}e^{ψ(t) − ψ(s)} = e^{X_s − ψ(s)}`. -/
theorem martingale_exp_sub_of_indep_increments {ψ : ι → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
    (hint : ∀ t, Integrable (fun ω ↦ Real.exp (X t ω)) P)
    (hmean : ∀ s t, s ≤ t → ∫ ω, Real.exp (X t ω - X s ω) ∂P = Real.exp (ψ t - ψ s)) :
    Martingale (fun t ω ↦ Real.exp (X t ω - ψ t)) 𝓕 P := by
  refine ⟨fun t ↦ Real.continuous_exp.comp_stronglyMeasurable
    ((hX t).sub stronglyMeasurable_const), fun s t hst ↦ ?_⟩
  have hfun : (fun ω ↦ Real.exp (X t ω - ψ t)) = Real.exp (-ψ t) • fun ω ↦ Real.exp (X t ω) := by
    funext ω
    rw [Pi.smul_apply, smul_eq_mul, ← Real.exp_add, neg_add_eq_sub]
  have hsmul : P[Real.exp (-ψ t) • fun ω ↦ Real.exp (X t ω) | 𝓕 s]
      =ᵐ[P] Real.exp (-ψ t) • P[fun ω ↦ Real.exp (X t ω) | 𝓕 s] :=
    condExp_smul _ _ _
  have hcond := condExp_exp_eq_of_indep_increment hX (hindep s t hst) (hint t)
  change P[fun ω ↦ Real.exp (X t ω - ψ t) | 𝓕 s] =ᵐ[P] fun ω ↦ Real.exp (X s ω - ψ s)
  rw [hfun]
  filter_upwards [hsmul, hcond] with ω h1 h2
  rw [h1, Pi.smul_apply, h2, hmean s t hst, smul_eq_mul, ← mul_assoc, ← Real.exp_add,
    ← Real.exp_add]
  congr 1
  ring

/-- **The exponential supermartingale of a process with independent increments.** If `X` is
adapted to `𝓕`, each increment `X_t − X_s` (`s ≤ t`) is independent of `𝓕_s` with
`𝔼[e^{X_t − X_s}] ≤ 1`, and each `e^{X_t}` is integrable, then `t ↦ e^{X_t}` is an
`𝓕`-supermartingale: `𝔼[e^{X_t} | 𝓕_s] = e^{X_s}·𝔼[e^{X_t − X_s}] ≤ e^{X_s}`
(`condExp_exp_eq_of_indep_increment`). -/
theorem supermartingale_exp_of_indep_increments (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
    (hint : ∀ t, Integrable (fun ω ↦ Real.exp (X t ω)) P)
    (hmean : ∀ s t, s ≤ t → ∫ ω, Real.exp (X t ω - X s ω) ∂P ≤ 1) :
    Supermartingale (fun t ω ↦ Real.exp (X t ω)) 𝓕 P := by
  refine ⟨fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (hX t), fun s t hst ↦ ?_, hint⟩
  filter_upwards [condExp_exp_eq_of_indep_increment hX (hindep s t hst) (hint t)] with ω h
  rw [h]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (hmean s t hst)

/-- **The compensated martingale of a process with independent increments.** If `X` is adapted
to `𝓕`, each increment `X_t − X_s` (`s ≤ t`) is independent of `𝓕_s` with mean `ψ(t) − ψ(s)`, and
each `X_t` is integrable, then `t ↦ X_t − ψ(t)` is an `𝓕`-martingale: the known value `X_s` comes
out of the conditional expectation and the increment, independent of `𝓕_s`, is replaced by its
mean (`condExp_indep_eq`). It is the additive companion of
`martingale_exp_sub_of_indep_increments`. -/
theorem martingale_sub_of_indep_increments {ψ : ι → ℝ} (hX : StronglyAdapted 𝓕 X)
    (hindep : ∀ s t, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ X t ω - X s ω) inferInstance) (𝓕 s) P)
    (hint : ∀ t, Integrable (X t) P)
    (hmean : ∀ s t, s ≤ t → ∫ ω, (X t ω - X s ω) ∂P = ψ t - ψ s) :
    Martingale (fun t ω ↦ X t ω - ψ t) 𝓕 P := by
  refine ⟨fun t ↦ (hX t).sub stronglyMeasurable_const, fun s t hst ↦ ?_⟩
  have hD : Measurable fun ω ↦ X t ω - X s ω :=
    ((hX t).mono (𝓕.le t)).measurable.sub ((hX s).mono (𝓕.le s)).measurable
  have hDi : Integrable (fun ω ↦ X t ω - X s ω) P := (hint t).sub (hint s)
  have hD_cond : P[fun ω ↦ X t ω - X s ω | 𝓕 s]
      =ᵐ[P] fun _ ↦ ∫ ω', (X t ω' - X s ω') ∂P :=
    condExp_indep_eq hD.comap_le (𝓕.le s)
      (Measurable.of_comap_le le_rfl).stronglyMeasurable (hindep s t hst)
  have hA := condExp_add (m := 𝓕 s) (hint s) hDi (μ := P)
  have hB := condExp_sub (m := 𝓕 s) ((hint s).add hDi) (integrable_const (ψ t)) (μ := P)
  have hC : P[X s | 𝓕 s] = X s := condExp_of_stronglyMeasurable (𝓕.le s) (hX s) (hint s)
  have hK : P[fun _ ↦ ψ t | 𝓕 s] = fun _ ↦ ψ t := condExp_const (𝓕.le s) _
  have hsplit : (fun ω ↦ X t ω - ψ t) = X s + (fun ω ↦ X t ω - X s ω) - fun _ ↦ ψ t := by
    funext ω
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  change P[fun ω ↦ X t ω - ψ t | 𝓕 s] =ᵐ[P] fun ω ↦ X s ω - ψ s
  rw [hsplit]
  filter_upwards [hA, hB, hD_cond] with ω h1 h2 h3
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [h2, h1, hC, hK, h3, hmean s t hst]
  simp only
  ring

end MathFinLib
