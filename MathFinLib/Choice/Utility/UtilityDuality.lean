/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.InadaUtility
public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Analysis.BipolarL0
public import MathFinLib.Probability.Analysis.FatouLowerBound
public import MathFinLib.Probability.Analysis.SemianalyticIntegral

/-!
# Utility duality between two polar sets of random variables

Let `C` and `D` be sets of nonnegative random variables on a probability space, each the polar of
the other for `E[g h] ≤ 1`, with `1 ∈ C` and an almost surely positive element of `D`
(`IsUtilityDualPair`). For an Inada utility `U` with conjugate `V` let

* `u(x) = sup_{g ∈ C} E[U(x g)]` be the primal value (`primalUtilityValue`),
* `v(y) = inf_{h ∈ D} E[V(y h)]` be the dual value (`dualUtilityValue`).

In a market, `x C` holds the terminal wealths that the initial wealth `x` can dominate, and `D` is
the closed convex solid hull of the densities of the pricing measures. This module has the two
values, the properties of a dual pair and weak duality `u(x) ≤ v(y) + x y`. The equality
`v(y) = sup_{x > 0} (u(x) - x y)` and its consequences are in two other modules:

* `Choice/Utility/RobustUtilityDuality` proves the equality for an investor with a set of priors.
  One prior is the case of a set with one element.
* `Choice/Utility/UtilityDualityOptimisers` states it for one prior, and has the dual optimiser, the
  smoothness of `u` and the primal optimiser.

Both values are extended real. The utility of zero wealth is `U(0+)`, and an expectation of the form
`∞ - ∞` counts as `-∞`. So the duality is an equation in `EReal`, for all Inada utilities: if `u` is
infinite, so is `v`.

The proof of the equality uses the conjugate over wealth in `(0, a]` in place of `V`
(`cappedConjugate`). It is finite, has bounded slopes, and increases to `V` with the cap `a`.

## Main definitions

* `primalUtilityValue`, `dualUtilityValue`: the values `u` and `v`.
* `IsUtilityDualPair`: two sets of random variables which are the polars of each other, with
  `1 ∈ C` and an almost surely positive element of `D`.
* `cappedMaximiser`, `cappedConjugate`: the maximiser and the maximum of `U(x) - x z` over the
  wealths `x` in `(0, a]`.
* `IsSupergradient`: the slope of a line which touches a function at a point and lies above it.

## Main results

* `IsUtilityDualPair.primalUtilityValue_le_add`: weak duality, for any function `U`.
* `IsUtilityDualPair.primalUtilityValue_lt_of_forall_le`: the primal value is strictly below every
  bound of the utility.
* `IsInadaUtility.utilityConjugate_le_of_cappedConjugate_le`: the conjugates over bounded wealth
  increase to the conjugate.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], section 3

## Tags

utility maximisation, incomplete market, convex duality, polar set, weak duality, Inada conditions,
supergradient, MSC 91G10, MSC 91B16, MSC 46E30, MSC 90C25, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {C D : Set (Ω → ℝ)} {U : ℝ → ℝ}
  {x y : ℝ}

/-- The **primal value** `u(x) = sup_{g ∈ C} E[U(x g)]`, with values in `[-∞, ∞]`. The utility of
zero wealth is `U(0+)`, and an expectation of the form `∞ - ∞` counts as `-∞`. -/
noncomputable def primalUtilityValue (P : Measure Ω) (U : ℝ → ℝ) (C : Set (Ω → ℝ)) (x : ℝ) :
    EReal :=
  ⨆ g ∈ C, erealIntegral P (fun ω ↦ extendedUtility U (x * g ω))

/-- The **dual value** `v(y) = inf_{h ∈ D} E[V(y h)]`, with values in `[-∞, ∞]`, where `V` is the
conjugate of `U`. An expectation of the form `∞ - ∞` counts as `-∞`; for a dual pair and an Inada
utility this case does not occur. -/
noncomputable def dualUtilityValue (P : Measure Ω) (U : ℝ → ℝ) (D : Set (Ω → ℝ)) (y : ℝ) : EReal :=
  ⨅ h ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω))

/-- Every element of `C` gives a lower bound of the primal value. -/
theorem le_primalUtilityValue {g : Ω → ℝ} (hg : g ∈ C) (x : ℝ) :
    erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) ≤ primalUtilityValue P U C x :=
  le_iSup₂ (f := fun g (_ : g ∈ C) ↦ erealIntegral P fun ω ↦ extendedUtility U (x * g ω)) g hg

/-- Every element of `D` gives an upper bound of the dual value. -/
theorem dualUtilityValue_le {h : Ω → ℝ} (hh : h ∈ D) (y : ℝ) :
    dualUtilityValue P U D y ≤ erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) :=
  iInf₂_le (f := fun h (_ : h ∈ D) ↦ erealIntegral P fun ω ↦ utilityConjugate U (y * h ω)) h hh

/-- Two sets `C` and `D` of random variables, each the polar of the other for `E[g h] ≤ 1`, with `1
∈ C` and an almost surely positive element of `D`. So both sets consist of nonnegative random
variables and are convex, solid and closed. The positive element of `D` makes `C` bounded in
probability (`boundedInMeasure_iff_exists_pos_mem_polarL0`). In the abstract theorem of Kramkov and
Schachermayer the positive element is not among the hypotheses; their market has one, the density of
an equivalent pricing measure. -/
structure IsUtilityDualPair (P : Measure Ω) (C D : Set (Ω → ℝ)) : Prop where
  left : C = polarL0 P D
  right : D = polarL0 P C
  one_mem : (fun _ ↦ 1) ∈ C
  exists_pos : ∃ h ∈ D, ∀ᵐ ω ∂P, 0 < h ω

/-! ### The conjugate over bounded wealth -/

/-- The **capped maximiser**: for an Inada utility and `a > 0`, the wealth in `(0, a]` that
maximises `U(x) - x z`, for every real `z`. -/
noncomputable def cappedMaximiser (U : ℝ → ℝ) (a z : ℝ) : ℝ :=
  inverseMarginal U (max z (deriv U a))

/-- The inverse marginal utility of an almost surely positive random variable is measurable. -/
theorem IsInadaUtility.aemeasurable_inverseMarginal {Z : Ω → ℝ} (hU : IsInadaUtility U)
    (hZ : AEMeasurable Z P) (hpos : ∀ᵐ ω ∂P, 0 < Z ω) :
    AEMeasurable (fun ω ↦ inverseMarginal U (Z ω)) P := by
  have hm : Measurable ((Ioi (0 : ℝ)).piecewise (inverseMarginal U) fun _ ↦ 0) :=
    hU.continuousOn_inverseMarginal.measurable_piecewise continuousOn_const measurableSet_Ioi
  refine (hm.comp_aemeasurable hZ).congr ?_
  filter_upwards [hpos] with ω hω
  simp [piecewise, hω]

/-- The **conjugate over bounded wealth**: for an Inada utility and `a > 0`, the maximum of
`U(x) - x z` over `0 < x ≤ a`, for every real `z`. -/
noncomputable def cappedConjugate (U : ℝ → ℝ) (a z : ℝ) : ℝ :=
  U (cappedMaximiser U a z) - cappedMaximiser U a z * z

section Capped

variable {a b z w : ℝ} (hU : IsInadaUtility U)
include hU

/-- The capped maximiser is positive. -/
theorem IsInadaUtility.cappedMaximiser_pos (ha : 0 < a) (z : ℝ) : 0 < cappedMaximiser U a z :=
  hU.inverseMarginal_pos (lt_max_of_lt_right (hU.deriv_pos ha))

/-- The capped maximiser is at most the cap. -/
theorem IsInadaUtility.cappedMaximiser_le (ha : 0 < a) (z : ℝ) : cappedMaximiser U a z ≤ a := by
  nth_rw 2 [← hU.inverseMarginal_deriv ha]
  exact hU.strictAntiOn_inverseMarginal.antitoneOn (hU.deriv_pos ha)
    (lt_max_of_lt_right (hU.deriv_pos ha)) (le_max_right _ _)

/-- The capped maximiser is continuous in the price of wealth. -/
theorem IsInadaUtility.continuous_cappedMaximiser (ha : 0 < a) : Continuous (cappedMaximiser U a) :=
  hU.continuousOn_inverseMarginal.comp_continuous (continuous_id.max continuous_const)
    fun _ ↦ lt_max_of_lt_right (hU.deriv_pos ha)

/-- The conjugate over bounded wealth is continuous on the whole line. -/
theorem IsInadaUtility.continuous_cappedConjugate (ha : 0 < a) : Continuous (cappedConjugate U a) :=
  (hU.continuousOn.comp_continuous (hU.continuous_cappedMaximiser ha)
    fun z ↦ hU.cappedMaximiser_pos ha z).sub
    ((hU.continuous_cappedMaximiser ha).mul continuous_id)

/-- The defining bound of the conjugate over bounded wealth: `U(x) - x z` is at most
`cappedConjugate U a z` for `0 < x ≤ a` and any real `z`. -/
theorem IsInadaUtility.le_cappedConjugate (hx : 0 < x) (hxa : x ≤ a) (z : ℝ) :
    U x - x * z ≤ cappedConjugate U a z := by
  have ha := hx.trans_le hxa
  have hm : 0 < max z (deriv U a) := lt_max_of_lt_right (hU.deriv_pos ha)
  have h1 := hU.le_add_deriv_mul_sub (hU.cappedMaximiser_pos ha z) hx
  unfold cappedConjugate
  have h2 : deriv U (cappedMaximiser U a z) = max z (deriv U a) := hU.deriv_inverseMarginal hm
  rw [h2] at h1
  rcases le_total (deriv U a) z with h | h
  · rw [max_eq_left h] at h1
    linarith
  · have h3 : cappedMaximiser U a z = a := by
      rw [cappedMaximiser, max_eq_right h, hU.inverseMarginal_deriv ha]
    rw [max_eq_right h] at h1
    rw [h3] at h1 ⊢
    nlinarith

/-- The conjugate over bounded wealth increases with the cap. -/
theorem IsInadaUtility.cappedConjugate_mono (ha : 0 < a) (hab : a ≤ b) (z : ℝ) :
    cappedConjugate U a z ≤ cappedConjugate U b z :=
  hU.le_cappedConjugate (hU.cappedMaximiser_pos ha z) ((hU.cappedMaximiser_le ha z).trans hab) z

/-- For a price `z ≥ 0` the conjugate over wealth in `(0, a]` is at most `U a`. -/
theorem IsInadaUtility.cappedConjugate_le (ha : 0 < a) (hz : 0 ≤ z) :
    cappedConjugate U a z ≤ U a := by
  have h1 := hU.strictMonoOn.monotoneOn (hU.cappedMaximiser_pos ha z) ha
    (hU.cappedMaximiser_le ha z)
  have h2 := mul_nonneg (hU.cappedMaximiser_pos ha z).le hz
  unfold cappedConjugate
  linarith

/-- A bound for the conjugates over bounded wealth, for caps that tend to infinity, is a bound for
the conjugate. -/
theorem IsInadaUtility.utilityConjugate_le_of_cappedConjugate_le {a : ℕ → ℝ}
    (ha : Tendsto a atTop atTop) {c : EReal}
    (h : ∀ n, (cappedConjugate U (a n) z : EReal) ≤ c) : utilityConjugate U z ≤ c := by
  refine iSup₂_le fun x hx ↦ ?_
  obtain ⟨n, hn⟩ := (ha.eventually_ge_atTop x).exists
  exact (EReal.coe_le_coe_iff.2 (hU.le_cappedConjugate hx hn z)).trans (h n)

end Capped

/-! ### Supergradients of concave functions -/

/-- `p` is a **supergradient** at `x` of the function `f` on `(0, ∞)`: the slope of a line which
touches `f` at `x` and lies above `f` on `(0, ∞)`. -/
def IsSupergradient (f : ℝ → ℝ) (x p : ℝ) : Prop := ∀ z, 0 < z → f z ≤ f x + p * (z - x)

/-- The one-sided derivatives of a concave function on `(0, ∞)` exist and are supergradients. -/
private theorem exists_isSupergradient_hasDerivWithinAt {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hx : 0 < x) : ∃ l r, (IsSupergradient f x l ∧ HasDerivWithinAt f l (Iio x) x) ∧
      IsSupergradient f x r ∧ HasDerivWithinAt f r (Ioi x) x := by
  have hxi : x ∈ interior (Ioi (0 : ℝ)) := by simpa using hx
  have hl := (hf.neg.hasDerivWithinAt_leftDeriv_of_mem_interior hxi).neg
  have hr := (hf.neg.hasDerivWithinAt_rightDeriv_of_mem_interior hxi).neg
  rw [neg_neg] at hl hr
  have hrl := neg_le_neg (hf.neg.leftDeriv_le_rightDeriv_of_mem_interior hxi)
  have key {p : ℝ} (hrp : -derivWithin (-f) (Ioi x) x ≤ p)
      (hpl : p ≤ -derivWithin (-f) (Iio x) x) : IsSupergradient f x p := by
    intro z hz
    rcases lt_trichotomy z x with h | rfl | h
    · have h1 := hf.le_slope_of_hasDerivWithinAt_Iio hz hx h hl
      rw [slope_def_field, le_div_iff₀ (sub_pos.2 h)] at h1
      nlinarith [mul_le_mul_of_nonneg_right hpl (sub_pos.2 h).le]
    · simp
    · have h1 := hf.slope_le_of_hasDerivWithinAt_Ioi hx hz h hr
      rw [slope_def_field, div_le_iff₀ (sub_pos.2 h)] at h1
      nlinarith [mul_le_mul_of_nonneg_right hrp (sub_pos.2 h).le]
  exact ⟨_, _, ⟨key hrl le_rfl, hl⟩, key le_rfl hrl, hr⟩

/-- A concave function on `(0, ∞)` has a supergradient at every `x > 0`. -/
theorem exists_isSupergradient {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) (hx : 0 < x) :
    ∃ p, IsSupergradient f x p := by
  obtain ⟨p, hp⟩ := hf.neg.exists_forall_add_inner_le isOpen_Ioi hx
  refine ⟨-p, fun z hz ↦ ?_⟩
  have := hp z hz
  simp only [Pi.neg_apply, RCLike.inner_apply, conj_trivial] at this
  linarith

/-- A concave function with only one supergradient at `x` is differentiable there. -/
theorem differentiableAt_of_forall_isSupergradient_eq {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f)
    (hx : 0 < x) (h : ∀ p q, IsSupergradient f x p → IsSupergradient f x q → p = q) :
    DifferentiableAt ℝ f x := by
  obtain ⟨l, r, ⟨h1, hl⟩, h2, hr⟩ := exists_isSupergradient_hasDerivWithinAt hf hx
  rw [h l r h1 h2] at hl
  have h3 := hl.Iic_of_Iio.union hr.Ici_of_Ioi
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at h3
  exact h3.differentiableAt

/-- The derivative of a concave function on `(0, ∞)` is a supergradient. -/
theorem isSupergradient_deriv {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Ioi 0) f) (hx : 0 < x)
    (hd : DifferentiableAt ℝ f x) : IsSupergradient f x (deriv f x) := fun _ hz ↦
  hf.le_add_deriv_mul_sub hx hz hd

/-! ### The two sets -/

/-- The combination `(s g + t h) / (s + t)` of two elements of a convex set of random variables. -/
theorem _root_.Convex.add_div_mem {E : Set (Ω → ℝ)} (hE : Convex ℝ E) {g h : Ω → ℝ} (hg : g ∈ E)
    (hh : h ∈ E) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s + t) :
    (fun ω ↦ (s * g ω + t * h ω) / (s + t)) ∈ E := by
  have h1 := hE hg hh (div_nonneg hs hst.le) (div_nonneg ht hst.le)
    (by rw [← add_div, div_self hst.ne'])
  convert h1 using 1
  ext ω
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

namespace IsUtilityDualPair

section Sets

variable (hCD : IsUtilityDualPair P C D)
include hCD

/-- The elements of `C` are nonnegative random variables. -/
theorem left_subset : C ⊆ nonnegL0 P := by
  rw [hCD.left]
  exact fun _ h ↦ h.1

/-- The elements of `D` are nonnegative random variables. -/
theorem right_subset : D ⊆ nonnegL0 P := by
  rw [hCD.right]
  exact fun _ h ↦ h.1

/-- `C` is convex, solid and closed. -/
theorem isConvexSolidClosed_left : IsConvexSolidClosed P C := by
  rw [hCD.left]
  exact isConvexSolidClosed_polarL0 hCD.right_subset

/-- `D` is convex, solid and closed. -/
theorem isConvexSolidClosed_right : IsConvexSolidClosed P D := by
  rw [hCD.right]
  exact isConvexSolidClosed_polarL0 hCD.left_subset

variable {g h : Ω → ℝ}

private theorem integrable_mul_and_le (hg : g ∈ C) (hh : h ∈ D) :
    Integrable (fun ω ↦ g ω * h ω) P ∧ ∫ ω, g ω * h ω ∂P ≤ 1 := by
  refine (lintegral_ofReal_le_iff
    ((hCD.left_subset hg).1.mul (hCD.right_subset hh).1) ?_ zero_le_one).1 ?_
  · filter_upwards [(hCD.left_subset hg).2, (hCD.right_subset hh).2] with ω h1 h2
    exact mul_nonneg h1 h2
  · rw [ENNReal.ofReal_one]
    rw [hCD.right] at hh
    exact hh.2 g hg

/-- For `g ∈ C` and `h ∈ D` the product `g h` is integrable. -/
theorem integrable_mul (hg : g ∈ C) (hh : h ∈ D) : Integrable (fun ω ↦ g ω * h ω) P :=
  (hCD.integrable_mul_and_le hg hh).1

/-- `E[g h] ≤ 1` for `g ∈ C` and `h ∈ D`, with the Bochner integral. -/
theorem integral_mul_le_one (hg : g ∈ C) (hh : h ∈ D) : ∫ ω, g ω * h ω ∂P ≤ 1 :=
  (hCD.integrable_mul_and_le hg hh).2

/-- The elements of `D` are integrable, because `1 ∈ C`. -/
theorem integrable_right (hh : h ∈ D) : Integrable h P := by
  simpa using hCD.integrable_mul hCD.one_mem hh

/-- The elements of `D` have mean at most one, because `1 ∈ C`. -/
theorem integral_right_le_one (hh : h ∈ D) : ∫ ω, h ω ∂P ≤ 1 := by
  simpa using hCD.integral_mul_le_one hCD.one_mem hh

private theorem aemeasurable_utilityConjugate (hh : h ∈ D) (U : ℝ → ℝ) (y : ℝ) :
    AEMeasurable (fun ω ↦ utilityConjugate U (y * h ω)) P :=
  (antitone_utilityConjugate U).measurable.comp_aemeasurable
    ((hCD.right_subset hh).1.const_mul y)

/-- A nonnegative `X` with `E[X h] ≤ x` for all `h ∈ D` belongs to `x C`, for `x > 0`. -/
theorem div_mem_left {X : Ω → ℝ} (hx : 0 < x) (hX : X ∈ nonnegL0 P)
    (h : ∀ h ∈ D, Integrable (fun ω ↦ X ω * h ω) P ∧ ∫ ω, X ω * h ω ∂P ≤ x) :
    (fun ω ↦ X ω / x) ∈ C := by
  rw [hCD.left]
  refine ⟨⟨hX.1.div_const x, ?_⟩, fun k hk ↦ ?_⟩
  · filter_upwards [hX.2] with ω hω using div_nonneg hω hx.le
  · have h1 (ω : Ω) : k ω * (X ω / x) = X ω * k ω / x := by ring
    simp_rw [h1]
    rw [← ofReal_integral_eq_lintegral_ofReal ((h k hk).1.div_const x) (by
      filter_upwards [hX.2, (hCD.right_subset hk).2] with ω h2 h3
      exact div_nonneg (mul_nonneg h2 h3) hx.le), integral_div]
    exact ENNReal.ofReal_le_one.2 ((div_le_one hx).2 (h k hk).2)

end Sets

/-! ### Weak duality and elementary bounds -/

section WeakDuality

variable [IsProbabilityMeasure P] (hCD : IsUtilityDualPair P C D) {g h : Ω → ℝ}
include hCD

private theorem erealIntegral_utilityConjugate_ne_bot (hh : h ∈ D) (y : ℝ) :
    erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) ≠ ⊥ := by
  refine ne_bot_of_le_ne_bot (EReal.coe_ne_bot (∫ ω, (U 1 - 1 * (y * h ω)) ∂P)) ?_
  rw [← erealIntegral_coe (f := fun ω ↦ U 1 - 1 * (y * h ω)) ((integrable_const _).sub
    (((hCD.integrable_right hh).const_mul y).const_mul 1))]
  exact erealIntegral_mono (ae_of_all _ fun ω ↦ le_utilityConjugate one_pos _)

/-- A finite dual functional is the mean of an integrable random variable. -/
theorem exists_integrable_dual (hh : h ∈ D)
    (hf : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) ≠ ⊤) :
    ∃ φ : Ω → ℝ, Integrable φ P ∧ (∀ᵐ ω ∂P, utilityConjugate U (y * h ω) = φ ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = ((∫ ω, φ ω ∂P : ℝ) : EReal) := by
  obtain ⟨φ, hφ, h1⟩ := exists_integrable_of_erealIntegral
    (hCD.aemeasurable_utilityConjugate hh U y)
    (hCD.erealIntegral_utilityConjugate_ne_bot hh y) hf
  exact ⟨φ, hφ, h1, by rw [← erealIntegral_coe hφ]; exact erealIntegral_congr h1⟩

/-- Weak duality for one `g` and one `h`. -/
private theorem erealIntegral_le_add (hx : 0 < x) (hy : 0 < y) (hg : g ∈ C) (hh : h ∈ D) :
    erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) ≤
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) + ((x * y : ℝ) : EReal) := by
  by_cases hf : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = ⊤
  · rw [hf, EReal.top_add_coe]
    exact le_top
  obtain ⟨φ, hφ, hφV, hval⟩ := hCD.exists_integrable_dual hh hf
  have hi := (hCD.integrable_mul hg hh).const_mul (x * y)
  calc erealIntegral P (fun ω ↦ extendedUtility U (x * g ω))
      ≤ erealIntegral P fun ω ↦ ((φ ω + x * y * (g ω * h ω) : ℝ) : EReal) := by
        refine erealIntegral_mono ?_
        filter_upwards [hφV, (hCD.left_subset hg).2] with ω h1 h2
        have h3 := extendedUtility_le_add (U := U) (mul_nonneg hx.le h2) (y * h ω)
        rw [h1, ← EReal.coe_add] at h3
        refine h3.trans (le_of_eq ?_)
        congr 2
        ring
    _ = ((∫ ω, φ ω ∂P + x * y * ∫ ω, g ω * h ω ∂P : ℝ) : EReal) := by
        rw [erealIntegral_coe (f := fun ω ↦ φ ω + x * y * (g ω * h ω)) (hφ.add hi),
          integral_add hφ hi, integral_const_mul]
    _ ≤ _ := by
        rw [hval, ← EReal.coe_add, EReal.coe_le_coe_iff]
        have := mul_le_mul_of_nonneg_left (hCD.integral_mul_le_one hg hh) (mul_pos hx hy).le
        linarith

/-- **Weak duality**: `u(x) ≤ v(y) + x y`. -/
theorem primalUtilityValue_le_add (hx : 0 < x) (hy : 0 < y) :
    primalUtilityValue P U C x ≤ dualUtilityValue P U D y + ((x * y : ℝ) : EReal) := by
  refine iSup₂_le fun g hg ↦ ?_
  rw [← EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  refine le_iInf₂ fun h hh ↦ ?_
  rw [EReal.sub_le_iff_le_add (Or.inl (EReal.coe_ne_bot _)) (Or.inl (EReal.coe_ne_top _))]
  exact hCD.erealIntegral_le_add hx hy hg hh

/-- Constant wealth gives `U(x) ≤ u(x)`, because `1 ∈ C`. -/
theorem coe_le_primalUtilityValue (hx : 0 < x) : (U x : EReal) ≤ primalUtilityValue P U C x := by
  simpa [extendedUtility_of_pos U hx] using le_primalUtilityValue (P := P) (U := U) hCD.one_mem x

/-- The primal value at `x > 0` is above `-∞`. -/
theorem bot_lt_primalUtilityValue (hx : 0 < x) : ⊥ < primalUtilityValue P U C x :=
  (EReal.bot_lt_coe _).trans_le (hCD.coe_le_primalUtilityValue hx)

/-- The dual value at `y > 0` is above `-∞`. -/
theorem bot_lt_dualUtilityValue (hy : 0 < y) : ⊥ < dualUtilityValue P U D y := by
  refine bot_lt_iff_ne_bot.2 fun h ↦ ?_
  have h1 := (hCD.coe_le_primalUtilityValue (U := U) one_pos).trans
    (hCD.primalUtilityValue_le_add one_pos hy)
  rw [h, EReal.bot_add] at h1
  exact (EReal.bot_lt_coe _).not_ge h1

/-- A dual value below `∞` at `y > 0` is a real number. -/
theorem coe_toReal_dualUtilityValue (hy : 0 < y) (hv : dualUtilityValue P U D y < ⊤) :
    ((dualUtilityValue P U D y).toReal : EReal) = dualUtilityValue P U D y :=
  EReal.coe_toReal hv.ne (hCD.bot_lt_dualUtilityValue hy).ne'

omit [IsProbabilityMeasure P] in
/-- The dual value is decreasing. -/
theorem antitone_dualUtilityValue : Antitone (dualUtilityValue P U D) := fun x z hxz ↦
  iInf₂_mono fun h hh ↦ erealIntegral_mono (by
    filter_upwards [(hCD.right_subset hh).2] with ω hω
    exact antitone_utilityConjugate U (mul_le_mul_of_nonneg_right hxz hω))

variable (hU : IsInadaUtility U)
include hU

omit [IsProbabilityMeasure P] in
/-- The primal value is increasing. -/
theorem monotone_primalUtilityValue : Monotone (primalUtilityValue P U C) := fun x z hxz ↦
  iSup₂_mono fun g hg ↦ erealIntegral_mono (by
    filter_upwards [(hCD.left_subset hg).2] with ω hω
    exact monotone_extendedUtility hU.strictMonoOn.monotoneOn (mul_le_mul_of_nonneg_right hxz hω))

omit [IsProbabilityMeasure P] in
/-- A finite expected utility is the mean of an integrable random variable. -/
theorem exists_integrable_primal (hg : g ∈ C)
    (hb : erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) ≠ ⊥)
    (ht : erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) ≠ ⊤) :
    ∃ φ : Ω → ℝ, Integrable φ P ∧ (∀ᵐ ω ∂P, extendedUtility U (x * g ω) = φ ω) ∧
      erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) = ((∫ ω, φ ω ∂P : ℝ) : EReal) := by
  obtain ⟨φ, hφ, h1⟩ := exists_integrable_of_erealIntegral
    (hU.measurable_extendedUtility.comp_aemeasurable
      ((hCD.left_subset hg).1.const_mul x)) hb ht
  exact ⟨φ, hφ, h1, by rw [← erealIntegral_coe hφ]; exact erealIntegral_congr h1⟩

/-- If `b` bounds the utility, the primal value is strictly below `b` at every wealth. -/
theorem primalUtilityValue_lt_of_forall_le {b : ℝ} (hb : ∀ z, 0 < z → U z ≤ b) (hx : 0 < x) :
    primalUtilityValue P U C x < b := by
  obtain ⟨h, hh, hpos⟩ := hCD.exists_pos
  have hm := (hCD.right_subset hh).1
  have hr (n : ℕ) : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.2 n.cast_add_one_pos
  -- the cost under `h` of the wealth which is optimal at the price `h / (n + 1)`, cut off at `n`
  let f : ℕ → Ω → ℝ := fun n ω ↦ min (inverseMarginal U (((n : ℝ) + 1)⁻¹ * h ω) * h ω) n
  have hfm (n) : AEMeasurable (f n) P :=
    ((hU.aemeasurable_inverseMarginal (hm.const_mul _)
      (hpos.mono fun ω hω ↦ mul_pos (hr n) hω)).mul hm).min aemeasurable_const
  have hf0 (n) : 0 ≤ᵐ[P] f n := by
    filter_upwards [hpos] with ω hω
    exact le_min (mul_pos (hU.inverseMarginal_pos (mul_pos (hr n) hω)) hω).le n.cast_nonneg
  have hfi (n) : Integrable (f n) P := by
    refine (integrable_const (n : ℝ)).mono' (hfm n).aestronglyMeasurable ?_
    filter_upwards [hf0 n] with ω hω using (Real.norm_of_nonneg hω).trans_le (min_le_right _ _)
  obtain ⟨n, hn⟩ : ∃ n, x < ∫ ω, f n ω ∂P := by
    by_contra! hle
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ ENNReal.ofReal (f n ω)) atTop (𝓝 ∞) := by
      filter_upwards [hpos] with ω hω
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ * h ω) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by simpa using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (h ω),
          .of_forall fun n ↦ mul_pos (hr n) hω⟩
      refine ENNReal.tendsto_ofReal_atTop.comp (tendsto_atTop.2 fun c ↦ ?_)
      filter_upwards [((hU.tendsto_inverseMarginal_zero.comp h1).atTop_mul_const
        hω).eventually_ge_atTop c, tendsto_natCast_atTop_atTop.eventually_ge_atTop c] with n h2 h3
      exact le_min h2 h3
    have h1 := lintegral_liminf_le' (μ := P) (u := atTop) fun n ↦ (hfm n).ennreal_ofReal
    rw [lintegral_congr_ae (hlim.mono fun ω hω ↦ hω.liminf_eq), lintegral_const, measure_univ,
      mul_one] at h1
    refine (h1.trans (liminf_le_of_frequently_le' (.of_forall fun n ↦ ?_))).not_gt
      (ENNReal.ofReal_lt_top (r := x))
    exact (ofReal_integral_eq_lintegral_ofReal (hfi n) (hf0 n)).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hle n))
  set r := ((n : ℝ) + 1)⁻¹
  have h1 : dualUtilityValue P U D r ≤ ((b - r * ∫ ω, f n ω ∂P : ℝ) : EReal) := by
    refine (dualUtilityValue_le hh r).trans ((erealIntegral_mono ?_).trans_eq
      ((erealIntegral_coe (f := fun ω ↦ b - r * f n ω)
        ((integrable_const b).sub ((hfi n).const_mul r))).trans ?_))
    · filter_upwards [hpos] with ω hω
      have h2 := mul_pos (hr n) hω
      rw [hU.utilityConjugate_eq h2, EReal.coe_le_coe_iff]
      have h3 := mul_le_mul_of_nonneg_left (min_le_left (inverseMarginal U (r * h ω) * h ω) n)
        (hr n).le
      linarith [hb _ (hU.inverseMarginal_pos h2)]
    · rw [integral_sub (integrable_const b) ((hfi n).const_mul r), integral_const_mul]
      simp
  refine ((hCD.primalUtilityValue_le_add hx (hr n)).trans (add_le_add_left h1 _)).trans_lt ?_
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
  linarith [mul_lt_mul_of_pos_left hn (hr n)]

end WeakDuality

end IsUtilityDualPair

end MathFinLib
