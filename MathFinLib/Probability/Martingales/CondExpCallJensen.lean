/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye, Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Conditional Jensen for the call payoff

Conditioning on less information lowers the expected call payoff:
`E[(E[X | m] − L)⁺] ≤ E[(X − L)⁺]` for an integrable `X` and a sub-σ-algebra `m`. This is
Mathlib's conditional Jensen inequality for the convex payoff `x ↦ (x − L)⁺`.

Two readings in the library. For a martingale `X` the call value `t ↦ E[(X_t − L)⁺]` is
non-decreasing (`integral_posPart_sub_mono_of_martingale` in
`Models/ModelFree/CalendarArbitrage`, the martingale half of the Gatheral–Jacquier calendar
condition). For overnight caplets it would order the forward-looking caplet below the
backward-looking one, once the rate fixed at the start of the accrual period is modelled as the
conditional expectation of the compounded rate; `Models/Rates/OvernightCompounding` does not
formalise that identification.

## Main results

* `two_mul_integral_max_sub_le` bounds the difference at equal means by half the L¹ error.
* `integral_posPart_sub_condExp_le`: `E[(E[X | m] − L)⁺] ≤ E[(X − L)⁺]`.
* `lintegral_ofReal_sub_condExp_le`: `E (a - E[H | m])⁺ ≤ E (a - H)⁺` for `a` measurable for
  `m`, with no integrability of `a`.

## References

* [A. Lyashenko and F. Mercurio, *Looking forward to backward-looking rates: A modeling
  framework for term rates replacing LIBOR*][LyashenkoMercurio2019]
* [J. Gatheral and A. Jacquier, *Arbitrage-free SVI volatility surfaces*][GatheralJacquier2014],
  Lemma 2.1

## Tags

conditional Jensen inequality, call payoff, conditional expectation, convex order,
MSC 60G42, MSC 91G20
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Set
open scoped ENNReal

/-- **Conditional Jensen for the call payoff.** For an integrable `X` on a finite measure space
and a sub-σ-algebra `m`, `E[(E[X | m] − L)⁺] ≤ E[(X − L)⁺]`: the level-`L` call on the
conditional expectation is worth at most the call on `X`. -/
theorem integral_posPart_sub_condExp_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {X : Ω → ℝ}
    (hX : Integrable X μ) (L : ℝ) :
    ∫ ω, (μ[X | m] ω - L)⁺ ∂μ ≤ ∫ ω, (X ω - L)⁺ ∂μ := by
  set φ : ℝ → ℝ := fun x ↦ (x - L)⁺
  have hcvx : ConvexOn ℝ univ φ :=
    ((convexOn_id convex_univ).sub (concaveOn_const L convex_univ)).sup
      (convexOn_const 0 convex_univ)
  have hφint : Integrable (φ ∘ X) μ := (hX.sub (integrable_const L)).pos_part
  have hJ := hcvx.map_condExp_le hm
    ((show Continuous φ by fun_prop).lowerSemicontinuous.lowerSemicontinuousOn univ)
    (by simp) isClosed_univ hX hφint
  calc ∫ ω, (μ[X | m] ω - L)⁺ ∂μ ≤ ∫ ω, (μ[φ ∘ X | m]) ω ∂μ :=
        integral_mono_ae (((integrable_condExp (m := m)).sub (integrable_const L)).pos_part)
          integrable_condExp hJ
    _ = ∫ ω, (X ω - L)⁺ ∂μ := integral_condExp hm

/-- **Conditioning decreases the mean shortfall**: for `a` measurable with respect to `m`,
`E (a - E[H | m])⁺ ≤ E (a - H)⁺`. No integrability of `a` is needed. -/
theorem lintegral_ofReal_sub_condExp_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {μ : @Measure Ω mΩ}
    [IsFiniteMeasure μ] (hm : m ≤ mΩ) {a H : Ω → ℝ} (ha : Measurable[m] a)
    (hH : Integrable H μ) :
    ∫⁻ ω, ENNReal.ofReal (a ω - μ[H | m] ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (a ω - H ω) ∂μ := by
  set E := μ[H | m]
  have hEm : Measurable[m] E := stronglyMeasurable_condExp.measurable
  set S : ℕ → Set Ω := fun n ↦ {ω | E ω < a ω ∧ |a ω| ≤ n}
  have hSm (n : ℕ) : MeasurableSet[m] (S n) := by
    let : MeasurableSpace Ω := m
    exact (measurableSet_lt hEm ha).inter (measurableSet_le ha.norm measurable_const)
  have hSmono : Monotone S := fun i j hij ω h ↦ ⟨h.1, h.2.trans (Nat.cast_le.2 hij)⟩
  have hbound (n : ℕ) :
      ∫⁻ ω in S n, ENNReal.ofReal (a ω - E ω) ∂μ ≤ ∫⁻ ω, ENNReal.ofReal (a ω - H ω) ∂μ := by
    have hai : Integrable a (μ.restrict (S n)) :=
      .of_bound (ha.mono hm le_rfl).aestronglyMeasurable n
        ((ae_restrict_mem (hm _ (hSm n))).mono fun ω h ↦ h.2)
    have haE : Integrable (fun ω ↦ a ω - E ω) (μ.restrict (S n)) :=
      hai.sub integrable_condExp.integrableOn
    have haH : Integrable (fun ω ↦ a ω - H ω) (μ.restrict (S n)) := hai.sub hH.integrableOn
    have e : ∫ ω in S n, (a ω - E ω) ∂μ = ∫ ω in S n, (a ω - H ω) ∂μ := by
      rw [integral_sub hai integrable_condExp.integrableOn, integral_sub hai hH.integrableOn,
        setIntegral_condExp hm hH (hSm n)]
    rw [← ofReal_integral_eq_lintegral_ofReal haE
      ((ae_restrict_mem (hm _ (hSm n))).mono fun ω h ↦ sub_nonneg.2 h.1.le), e]
    calc ENNReal.ofReal (∫ ω in S n, (a ω - H ω) ∂μ)
        ≤ ENNReal.ofReal (∫ ω in S n, max (a ω - H ω) 0 ∂μ) :=
          ENNReal.ofReal_le_ofReal (integral_mono haH haH.pos_part fun ω ↦ le_max_left _ _)
      _ = ∫⁻ ω in S n, ENNReal.ofReal (a ω - H ω) ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal haH.pos_part
            (.of_forall fun ω ↦ le_max_right _ _)]
          simp [ENNReal.ofReal_max]
      _ ≤ _ := setLIntegral_le_lintegral _ _
  have hU : ∫⁻ ω, ENNReal.ofReal (a ω - E ω) ∂μ
      = ∫⁻ ω in ⋃ n, S n, ENNReal.ofReal (a ω - E ω) ∂μ := by
    refine (setLIntegral_eq_of_support_subset fun ω h ↦ mem_iUnion.2 ?_).symm
    obtain ⟨n, hn⟩ := exists_nat_ge |a ω|
    exact ⟨n, sub_pos.1 (ENNReal.ofReal_pos.1 (pos_iff_ne_zero.2 h)), hn⟩
  rw [hU, setLIntegral_iUnion_of_directed _ hSmono.directed_le]
  exact iSup_le hbound

/-- At equal means only the absolute-value term of `2x⁺ = |x| + x` contributes to
the difference of expected positive parts. -/
theorem two_mul_integral_max_sub_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : Integrable X μ) (hY : Integrable Y μ)
    (hm : (∫ ω, X ω ∂μ) = ∫ ω, Y ω ∂μ) :
    2 * ((∫ ω, max (X ω) 0 ∂μ) - (∫ ω, max (Y ω) 0 ∂μ)) ≤ ∫ ω, |X ω - Y ω| ∂μ := by
  have h (Z : Ω → ℝ) (hZ : Integrable Z μ) :
      2 * (∫ ω, max (Z ω) 0 ∂μ) = (∫ ω, |Z ω| ∂μ) + ∫ ω, Z ω ∂μ := by
    rw [← integral_const_mul, ← integral_add hZ.abs hZ]
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    beta_reduce
    rcases le_total 0 (Z ω) with h0 | h0
    · rw [max_eq_left h0, abs_of_nonneg h0, two_mul]
    · rw [max_eq_right h0, abs_of_nonpos h0, neg_add_cancel, mul_zero]
  rw [mul_sub, h X hX, h Y hY, hm, add_sub_add_right_eq_sub, ← integral_sub hX.abs hY.abs]
  exact integral_mono (hX.abs.sub hY.abs) (hX.sub hY).abs fun ω ↦ abs_sub_abs_le_abs_sub _ _

end MathFinLib
