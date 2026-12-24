/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# What does the curve depend on when the short rate is zero?

The short rate has been at zero for months. A desk uses Black's model: a shadow rate `X` follows

`dX = κ (θ - X) dt + v dB`

and the short rate is `max(X, 0)`, because cash can be held at no cost. The desk wants to value its
zero-coupon bonds at later dates. Does it have to keep the path of the shadow rate since today, or
is one table enough?

One table is enough. The price at `s` of one unit paid at `T` is `bond κ θ v (T - s) (X s)`
(`bondPrice_eq_bond`): a function of the time to maturity and of the shadow rate at `s`, the same
function at every date `s`. The state `X s` is enough. The short rate at `s` is zero for every
`X s ≤ 0`, so it does not determine `X s`. The table can be interpolated in the state, since it is
continuous there (`continuous_bond`), and its entries lie in `(0, 1]` (`bond_mem`), so no bond
costs more than its face value.

Two systems of the bank may solve the equation in different ways. If both start at today's shadow
rate and use the same driver, they quote the same prices at every date, almost surely
(`exists_shadowRate`).

**Source of inputs.** The model is Black (1995); the shadow rate with a constant volatility is the
case solved by Gorovoi and Linetsky (2004). The parameters `κ`, `θ`, `v` are any real numbers; the
desk calibrates them.

**Assumed.** `Q` is the pricing measure and `B` is a Brownian motion under it. The market is
`Market.ofShortRate`, for which `Q` is a pricing measure (`Market.isPricingMeasure_ofShortRate`).
The shadow rate at time zero has a finite second moment, for example because it is known.
`exists_shadowRate` takes it as a known number, and asks that the filtration contains the null sets
at time zero.

**Limits.** The theorem says that the table exists, and which mean it is. It gives no formula and no
numerical method. That the price does change with a shadow rate below zero, so that the short rate
alone is not a sufficient state, is not proved here. The shadow rate is not observed; it has to be
inferred from the curve.

## References

* [F. Black, *Interest rates as options*][Black1995]
* [V. Gorovoi and V. Linetsky, *Black's model of interest rates as options, eigenfunction expansions
  and Japanese interest rates*][GorovoiLinetsky2004]
-/

@[expose] public section

noncomputable section

namespace MathFinLib.Examples.ShadowRateBond

open MeasureTheory ProbabilityTheory Set
open MathFinLib.Contracts MathFinLib.ItoIntegralL2
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonNoise
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal BoundedContinuousFunction

variable (κ θ v : ℝ)

/-- Mean reversion of the shadow rate to `θ` at the speed `κ`. -/
def drift (_ : ℝ≥0) (x : Unit → ℝ) (_ : Unit) : ℝ := κ * (θ - x ())

/-- The constant volatility of the shadow rate. -/
def vol (_ : ℝ≥0) (_ : Unit → ℝ) (_ _ : Unit) : ℝ := v

lemma isLipschitzCoeff : IsLipschitzCoeff (drift κ θ) (vol v) :=
  isLipschitzCoeff_scalar (b := fun x ↦ κ * (θ - x)) (σ := fun _ _ ↦ v)
    (Lb := ‖κ‖₊) (Lσ := 0) (.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, show κ * (θ - x) - κ * (θ - y) = κ * (y - x) by ring, abs_mul,
        abs_sub_comm y x, coe_nnNorm, Real.norm_eq_abs]) fun _ ↦ LipschitzWith.const v

/-- The integral of the short rate `max(x, 0)` along a path of the shadow rate. -/
def integratedRate (t : ℝ≥0) (x : C(ℝ≥0, Unit → ℝ)) : ℝ :=
  ∫ u in Ioc 0 t, max (x u ()) 0 ∂timeMeasure

lemma continuous_integratedRate (t : ℝ≥0) : Continuous (integratedRate t) :=
  continuous_setIntegral_timeMeasure_Ioc
    (F := fun (x : C(ℝ≥0, Unit → ℝ)) (u : ℝ≥0) ↦ max (x u ()) 0)
    (((continuous_apply ()).comp ContinuousEval.continuous_eval).max continuous_const)
    continuous_const continuous_const

lemma integratedRate_nonneg (t : ℝ≥0) (x : C(ℝ≥0, Unit → ℝ)) : 0 ≤ integratedRate t x :=
  integral_nonneg fun _ ↦ le_max_right _ _

/-- The discount factor over the time `t`, as a bounded continuous function of the path. -/
def discount (t : ℝ≥0) : C(ℝ≥0, Unit → ℝ) →ᵇ ℝ :=
  .ofNormedAddCommGroup (fun x ↦ Real.exp (-integratedRate t x))
    (Real.continuous_exp.comp (continuous_integratedRate t).neg) 1 fun x ↦ by
      rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
      exact integratedRate_nonneg t x

/-- The bond table: the price of one unit paid after the time `t`, if the shadow rate is `x`. -/
def bond (t : ℝ≥0) (x : ℝ) : ℝ :=
  ∫ w, discount t w ∂(solutionKernel (isLipschitzCoeff κ θ v) fun _ ↦ x)

/-- The table is continuous in the shadow rate. -/
theorem continuous_bond (t : ℝ≥0) : Continuous (bond κ θ v t) :=
  (continuous_integral_solutionKernel (isLipschitzCoeff κ θ v) (discount t)).comp
    (continuous_pi fun _ ↦ continuous_id)

/-- A bond is worth more than zero and at most its face value. -/
theorem bond_mem (t : ℝ≥0) (x : ℝ) : bond κ θ v t x ∈ Ioc (0 : ℝ) 1 := by
  have hi := (discount t).integrable (solutionKernel (isLipschitzCoeff κ θ v) fun _ ↦ x)
  refine ⟨integral_exp_pos hi, ?_⟩
  refine (integral_mono hi (integrable_const 1) fun w ↦ ?_).trans_eq (by simp)
  exact Real.exp_le_one_iff.2 (neg_nonpos.2 (integratedRate_nonneg t w))

variable {κ θ v} {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {ℱ : Filtration ℝ≥0 mΩ} {B : Unit → ℝ≥0 → Ω → ℝ} {hB : IsBrownianFamily B ℱ Q}
  {X : Ω → C(ℝ≥0, Unit → ℝ)}

/-- The integrated short rate has a mean, by the second moment of the shadow rate. -/
lemma integrable_integratedRate (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : SolvesSDE hB (drift κ θ) (vol v) X) (hx : ∫⁻ ω, ‖X ω 0‖ₑ ^ 2 ∂Q ≠ ∞)
    (t : ℝ≥0) : Integrable (fun ω ↦ integratedRate t (X ω)) Q := by
  obtain ⟨K, hK⟩ := isLipschitzCoeff κ θ v t
  have h1 := (hX t).lintegral_iSup_sq_le hBc hK
  refine ⟨((continuous_integratedRate t).measurable.comp hX.measurable).aestronglyMeasurable, ?_⟩
  have h3 (ω : Ω) : ‖integratedRate t (X ω)‖ₑ ≤ t * (1 + (⨆ s ≤ t, ‖X ω s‖ₑ) ^ 2) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
    refine (setLIntegral_mono' (g := fun _ ↦ 1 + (⨆ s ≤ t, ‖X ω s‖ₑ) ^ 2) measurableSet_Ioc
      fun u hu ↦ ?_).trans_eq (by simp [timeMeasure_Ioc, mul_comm])
    have h4 : ‖max (X ω u ()) 0‖ₑ ≤ ‖X ω u‖ₑ := eNorm_le_iff_norm_le.2 <| by
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((le_abs_self _).trans (norm_le_pi_norm (X ω u) ())) (norm_nonneg _)
    refine (h4.trans (enorm_le_runningSup (fun s ↦ X ω s) hu.2)).trans ?_
    rcases le_total (⨆ s ≤ t, ‖X ω s‖ₑ) 1 with h | h
    · exact h.trans le_self_add
    · exact (le_self_pow h two_ne_zero).trans le_add_self
  refine (lintegral_mono h3).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_left measurable_const]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨by simp, h1.trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨hx.lt_top, by simp⟩))⟩)

/-- The short-rate market of the model, with the zero-coupon bonds of all maturities as assets. -/
abbrev market (Q : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (X : Ω → C(ℝ≥0, Unit → ℝ)) :
    Market ℝ≥0 Ω :=
  .ofShortRate Q ℱ (fun t ω ↦ integratedRate t (X ω)) id

/-- **One table for all dates.** The price at `s` of one unit paid at `T` is the entry of the table
for the time to maturity `T - s` and the shadow rate at `s`. -/
theorem bondPrice_eq_bond (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hX : SolvesSDE hB (drift κ θ) (vol v) X) (hx : ∫⁻ ω, ‖X ω 0‖ₑ ^ 2 ∂Q ≠ ∞)
    {s T : ℝ≥0} (hsT : s ≤ T) :
    bondPrice Q ℱ (market Q ℱ X).deflator s T =ᵐ[Q] fun ω ↦ bond κ θ v (T - s) (X ω s ()) := by
  have hρ : Measurable (Function.uncurry fun (_ : ℝ≥0) (x : Unit → ℝ) ↦ max (x ()) 0) := by
    fun_prop
  have hN (t : ℝ≥0) : (market Q ℱ X).numeraire t
      =ᵐ[Q] fun ω ↦ Real.exp (∫ u in Ioc 0 t, max (X ω u ()) 0 ∂timeMeasure) := by
    have h1 : StronglyMeasurable[ℱ t] fun ω ↦ integratedRate t (X ω) :=
      AdaptedDrift.stronglyAdapted_driftPath_of_continuous (b := fun u ω ↦ max (X ω u ()) 0)
        (fun u ↦ (((measurable_pi_apply ()).comp (hX.measurable_apply u)).max
          measurable_const).stronglyMeasurable) (fun ω ↦ by fun_prop) t
    exact (condExp_of_aestronglyMeasurable' (ℱ.le t) h1.aestronglyMeasurable
      (integrable_integratedRate hBc hX hx t)).fun_comp Real.exp
  refine Market.bondPrice_ae_eq_integral_solutionKernel (M := market Q ℱ X)
    (isLipschitzCoeff κ θ v) hBc hX hρ (ae_of_all _ fun ω t ↦ ?_) hN hsT ?_
  · have h1 : Continuous fun u ↦ max (X ω u ()) 0 := by fun_prop
    exact (h1.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · refine .of_bound (Market.measurable_deflator _ _).aestronglyMeasurable 1 ?_
    filter_upwards [hN 0, hN T] with ω h1 h2
    rw [Real.norm_of_nonneg (Market.deflator_pos _ _ _).le, Market.deflator, h1, h2,
      ← Real.exp_sub, Real.exp_le_one_iff]
    simp only [Ioc_self, setIntegral_empty, zero_sub, neg_nonpos]
    exact integratedRate_nonneg T (X ω)

/-- **One model, one quote.** From a known shadow rate `x₀` today the equation has a solution `X`
for the given driver. Every solution from `x₀` with that driver, however it was found, prices the
bonds at `s` by the entries of the table at `X s`. -/
theorem exists_shadowRate (h0 : nullsAlg mΩ Q ≤ ℱ 0)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (x₀ : ℝ) :
    ∃ X, SolvesSDE hB (drift κ θ) (vol v) X ∧ (∀ᵐ ω ∂Q, X ω 0 = fun _ ↦ x₀) ∧
      ∀ X', SolvesSDE hB (drift κ θ) (vol v) X' → (∀ᵐ ω ∂Q, X' ω 0 = fun _ ↦ x₀) →
        ∀ s T, s ≤ T → bondPrice Q ℱ (market Q ℱ X').deflator s T
          =ᵐ[Q] fun ω ↦ bond κ θ v (T - s) (X ω s ()) := by
  obtain ⟨X, hX, hX0, hunique⟩ := (isLipschitzCoeff κ θ v).exists_unique_solvesSDE h0 hB hBc
    (y := fun _ _ ↦ x₀) measurable_const
  refine ⟨X, hX, hX0, fun X' hX' hX'0 s T hsT ↦ ?_⟩
  have hx : ∫⁻ ω, ‖X' ω 0‖ₑ ^ 2 ∂Q ≠ ∞ := by
    have h1 : (fun ω ↦ ‖X' ω 0‖ₑ ^ 2) =ᵐ[Q] fun _ ↦ ‖(fun _ ↦ x₀ : Unit → ℝ)‖ₑ ^ 2 :=
      hX'0.mono fun _ h ↦ congrArg (fun y : Unit → ℝ ↦ ‖y‖ₑ ^ 2) h
    rw [lintegral_congr_ae h1, lintegral_const, measure_univ, mul_one]
    exact ENNReal.pow_ne_top eNorm_ne_top
  filter_upwards [bondPrice_eq_bond hBc hX' hx hsT, hunique X' hX' hX'0] with ω h1 h2
  rw [h1, h2]

end MathFinLib.Examples.ShadowRateBond
