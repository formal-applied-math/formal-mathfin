/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.RiskAversion
public import MathFinLib.Probability.Analysis.AffineMinorant
public import MathFinLib.Probability.Analysis.ConcaveDeriv
public import Mathlib.Analysis.Calculus.Darboux
public import Mathlib.Data.EReal.Operations
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Inada utilities, conjugates and asymptotic elasticity

An **Inada utility** is a strictly concave differentiable function `U` on `(0, ∞)` whose marginal
utility `U'` tends to `∞` at zero wealth and to `0` at infinite wealth. It is then strictly
increasing and continuously differentiable, and `U'` is a bijection of `(0, ∞)`
(`isInadaUtility_iff` compares the definition with the customary list of properties).

* **The conjugate.** `V(y) = sup_{x > 0} (U(x) - x y)` is attained at `I(y)`, where `I` is the
  inverse of `U'`. So `V` is finite for `y > 0`, strictly convex, strictly decreasing and
  continuously differentiable with `V' = -I`, and `U(x) = inf_{y > 0} (V(y) + x y)`.
* **Zero wealth.** A random wealth may be zero, where `U` has the limit `U(0+)`, possibly `-∞`.
  `extendedUtility` has this value there. It satisfies `U(x) ≤ V(y) + x y` for all `x ≥ 0` and all
  real `y`.
* **Asymptotic elasticity.** `AE(U) = limsup_{x → ∞} x U'(x) / U(x)`. If it is below one, then
  `V(μ y) ≤ A + 2 |V(y)|` for some `μ < 1`, some `A` and all `y > 0`: a smaller price of wealth
  raises the conjugate at most by a constant factor and a constant.

Values of utilities are real, and those of `utilityConjugate`, `extendedUtility` and
`asymptoticElasticity` are extended real, so the statements need no convention for `∞`.

## Main definitions

* `IsInadaUtility`: Inada utilities.
* `inverseMarginal`: the inverse `I` of the marginal utility.
* `utilityConjugate`: the conjugate `V`.
* `extendedUtility`: the utility on `[0, ∞)`, with the value `U(0+)` at `0`.
* `asymptoticElasticity`: the asymptotic elasticity.

## Main results

* `isInadaUtility_iff`: an Inada utility is a strictly increasing, strictly concave and continuously
  differentiable function with `U'(0+) = ∞` and `U'(∞) = 0`.
* `IsInadaUtility.utilityConjugate_eq`, `IsInadaUtility.hasDerivAt_utilityConjugate`,
  `IsInadaUtility.contDiffOn_utilityConjugate`, `IsInadaUtility.strictConvexOn_utilityConjugate`:
  the conjugate is attained at `I(y)`, `V' = -I`, `V` is `C¹` and strictly convex.
* `IsInadaUtility.eq_iInf_utilityConjugate`: `U` is the conjugate of `V`.
* `IsInadaUtility.asymptoticElasticity_mem_Icc`: `0 ≤ AE(U) ≤ 1` if `U` is positive somewhere.
* `IsInadaUtility.exists_utilityConjugate_mul_le`: the growth of `V` at `0` if `AE(U) < 1`.
* `isInadaUtility_log`, `isInadaUtility_crraUtility`, `asymptoticElasticity_log`,
  `asymptoticElasticity_crraUtility`: the logarithm, with elasticity `0`, and the utilities of
  constant relative risk aversion `γ ≠ 1`, with elasticity `1 - γ`.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], sections 2 and 6

## Tags

utility function, Inada conditions, marginal utility, convex conjugate, Legendre transform,
asymptotic elasticity, power utility, logarithmic utility, MSC 91B16, MSC 26A51, JEL D81
-/

@[expose] public section

namespace MathFinLib

open Filter Set
open scoped Topology

variable {U : ℝ → ℝ} {x y z : ℝ}

/-- An **Inada utility** on the half-line of positive wealth: `U` is strictly concave and
differentiable on `(0, ∞)`, and its derivative tends to `∞` at `0` and to `0` at `∞`. The values of
`U` outside `(0, ∞)` play no role. -/
structure IsInadaUtility (U : ℝ → ℝ) : Prop where
  strictConcaveOn : StrictConcaveOn ℝ (Ioi 0) U
  differentiableAt : ∀ x, 0 < x → DifferentiableAt ℝ U x
  tendsto_deriv_zero : Tendsto (deriv U) (𝓝[>] 0) atTop
  tendsto_deriv_atTop : Tendsto (deriv U) atTop (𝓝 0)

/-- The **inverse marginal utility** `I = (U')⁻¹`: for an Inada utility and `y > 0`, the wealth
`I(y) > 0` at which the marginal utility is `y`. For `y ≤ 0` the value has no meaning. -/
noncomputable def inverseMarginal (U : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn (deriv U) (Ioi 0) y

/-- The **conjugate** `V(y) = sup_{x > 0} (U(x) - x y)`, with values in `(-∞, ∞]`. For an Inada
utility it is finite for `y > 0`, it is `sup U` at `0`, and `∞` for `y < 0`. -/
noncomputable def utilityConjugate (U : ℝ → ℝ) (y : ℝ) : EReal :=
  ⨆ x ∈ Ioi (0 : ℝ), ((U x - x * y : ℝ) : EReal)

/-- The utility of a wealth in `[0, ∞)`, with values in `[-∞, ∞)`: `U x` for `x > 0`, the infimum of
`U` on `(0, ∞)` for `x = 0`, and `-∞` for a negative `x`. For an increasing `U` the value at `0` is
the limit `U(0+)`, which may be `-∞`. -/
noncomputable def extendedUtility (U : ℝ → ℝ) (x : ℝ) : EReal :=
  if 0 < x then (U x : EReal) else if x = 0 then ⨅ z ∈ Ioi (0 : ℝ), (U z : EReal) else ⊥

/-- The **asymptotic elasticity** `AE(U) = limsup_{x → ∞} x U'(x) / U(x)`, in `[-∞, ∞]`. -/
noncomputable def asymptoticElasticity (U : ℝ → ℝ) : EReal :=
  limsup (fun x ↦ ((x * deriv U x / U x : ℝ) : EReal)) atTop

/-! ### The conjugate -/

/-- The defining bound of the conjugate: `U(x) - x y ≤ V(y)` for `x > 0` and any real `y`. -/
theorem le_utilityConjugate (hx : 0 < x) (y : ℝ) :
    ((U x - x * y : ℝ) : EReal) ≤ utilityConjugate U y :=
  le_iSup₂_of_le x hx le_rfl

/-- The conjugate of any function is above `-∞`. -/
theorem utilityConjugate_ne_bot (U : ℝ → ℝ) (y : ℝ) : utilityConjugate U y ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_utilityConjugate one_pos y)

/-- The conjugate of any function is convex. -/
theorem utilityConjugate_add_le {s t a b p q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hp : utilityConjugate U s ≤ p) (hq : utilityConjugate U t ≤ q) :
    utilityConjugate U (a * s + b * t) ≤ ((a * p + b * q : ℝ) : EReal) := by
  refine iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_
  have h1 := EReal.coe_le_coe_iff.1 ((le_utilityConjugate hx s).trans hp)
  have h2 := EReal.coe_le_coe_iff.1 ((le_utilityConjugate hx t).trans hq)
  calc U x - x * (a * s + b * t) = a * (U x - x * s) + b * (U x - x * t) := by
        linear_combination -(U x) * hab
    _ ≤ a * p + b * q :=
        add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)

/-- The conjugate of any function is decreasing. -/
theorem antitone_utilityConjugate (U : ℝ → ℝ) : Antitone (utilityConjugate U) := fun _ _ h ↦
  iSup₂_mono fun _ hx ↦ EReal.coe_le_coe_iff.2
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h (le_of_lt hx)) _)

/-! ### Utility on the closed half-line -/

/-- For a positive wealth the extended utility is the utility. -/
theorem extendedUtility_of_pos (U : ℝ → ℝ) (hx : 0 < x) : extendedUtility U x = U x :=
  ite_eq_left hx

/-- The extended utility is below `∞`. -/
theorem extendedUtility_ne_top (U : ℝ → ℝ) (x : ℝ) : extendedUtility U x ≠ ⊤ := by
  unfold extendedUtility
  split_ifs
  · exact EReal.coe_ne_top _
  · exact ne_top_of_le_ne_top (EReal.coe_ne_top (U 1)) (iInf₂_le 1 one_pos)
  · exact bot_ne_top

/-- The utility of a wealth `x ≥ 0` is at most `V(y) + x y`. -/
theorem extendedUtility_le_add (hx : 0 ≤ x) (y : ℝ) :
    extendedUtility U x ≤ utilityConjugate U y + ((x * y : ℝ) : EReal) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, EReal.coe_zero, add_zero, extendedUtility, ite_eq_right (lt_irrefl _),
      ite_eq_left rfl]
    induction hV : utilityConjugate U y with
    | bot => exact absurd hV (utilityConjugate_ne_bot U y)
    | top => exact le_top
    | coe w =>
      by_contra! h
      obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.1 h
      have hwc : 0 < c - w := sub_pos.2 (EReal.coe_lt_coe_iff.1 hc)
      have hz : 0 < (c - w) / (|y| + 1) := by positivity
      have h1 := EReal.coe_lt_coe_iff.1 (hc'.trans_le (iInf₂_le _ hz))
      have h2 := le_utilityConjugate (U := U) hz y
      rw [hV, EReal.coe_le_coe_iff] at h2
      have h3 : (c - w) / (|y| + 1) * y ≤ c - w := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left ((le_abs_self y).trans (by linarith)) hwc.le
      linarith
  · rw [extendedUtility_of_pos U hx]
    calc (U x : EReal) = ((U x - x * y : ℝ) : EReal) + ((x * y : ℝ) : EReal) := by
          rw [← EReal.coe_add, sub_add_cancel]
      _ ≤ _ := add_le_add_left (le_utilityConjugate hx y) _

/-- The extended utility of an increasing utility is increasing on the whole line. -/
theorem monotone_extendedUtility (hU : MonotoneOn U (Ioi 0)) : Monotone (extendedUtility U) := by
  intro x z hxz
  unfold extendedUtility
  split_ifs with h1 h2 h3 h2 h3 h4 h3 h4
  any_goals first | exact bot_le | exact le_rfl | (exfalso; grind)
  · exact EReal.coe_le_coe_iff.2 (hU h1 h2 hxz)
  · exact iInf₂_le z ‹_›

namespace IsInadaUtility

variable (hU : IsInadaUtility U)
include hU

/-- The marginal utility is strictly decreasing. -/
theorem strictAntiOn_deriv : StrictAntiOn (deriv U) (Ioi 0) :=
  hU.strictConcaveOn.strictAntiOn_deriv hU.differentiableAt

/-- The marginal utility is positive. -/
theorem deriv_pos (hx : 0 < x) : 0 < deriv U x := by
  have h1 : (0 : ℝ) < x + 1 := by linarith
  refine lt_of_le_of_lt ?_ (hU.strictAntiOn_deriv hx h1 (lt_add_one x))
  refine le_of_tendsto hU.tendsto_deriv_atTop ?_
  filter_upwards [eventually_ge_atTop (x + 1)] with z hz
  exact hU.strictAntiOn_deriv.antitoneOn h1 (h1.trans_le hz) hz

/-- An Inada utility is continuous on `(0, ∞)`. -/
theorem continuousOn : ContinuousOn U (Ioi 0) :=
  fun x hx ↦ (hU.differentiableAt x hx).continuousAt.continuousWithinAt

/-- An Inada utility is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn : StrictMonoOn U (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0) hU.continuousOn fun x hx ↦
    hU.deriv_pos (by simpa using hx)

/-- Marginal utility bounds utility from above. -/
theorem le_add_deriv_mul_sub (hx : 0 < x) (hz : 0 < z) : U z ≤ U x + deriv U x * (z - x) :=
  hU.strictConcaveOn.concaveOn.le_add_deriv_mul_sub hx hz (hU.differentiableAt x hx)

/-- The marginal utility is a bijection of `(0, ∞)`. -/
theorem bijOn_deriv : BijOn (deriv U) (Ioi 0) (Ioi 0) := by
  refine ⟨fun x hx ↦ hU.deriv_pos hx, hU.strictAntiOn_deriv.injOn, fun y hy ↦ ?_⟩
  have hc : OrdConnected (deriv U '' Ioi 0) :=
    ordConnected_Ioi.image_deriv hU.differentiableAt
  obtain ⟨a, ha, hya⟩ := ((hU.tendsto_deriv_zero.eventually (eventually_ge_atTop y)).and
    self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hyb⟩ := ((hU.tendsto_deriv_atTop.eventually (gt_mem_nhds hy)).and
    (eventually_gt_atTop 0)).exists
  exact hc.out (mem_image_of_mem _ hyb) (mem_image_of_mem _ hya) ⟨hb.le, ha⟩

/-- The marginal utility is continuous. -/
theorem continuousOn_deriv : ContinuousOn (deriv U) (Ioi 0) :=
  hU.strictConcaveOn.concaveOn.continuousOn_deriv isOpen_Ioi hU.differentiableAt

/-- An Inada utility is continuously differentiable on `(0, ∞)`. -/
theorem contDiffOn : ContDiffOn ℝ 1 U (Ioi 0) :=
  hU.strictConcaveOn.concaveOn.contDiffOn_one isOpen_Ioi hU.differentiableAt

/-- `I(y) > 0` for `y > 0`. -/
theorem inverseMarginal_pos (hy : 0 < y) : 0 < inverseMarginal U y :=
  Function.invFunOn_mem (hU.bijOn_deriv.surjOn hy)

/-- `U'(I(y)) = y` for `y > 0`. -/
theorem deriv_inverseMarginal (hy : 0 < y) : deriv U (inverseMarginal U y) = y :=
  Function.invFunOn_eq (hU.bijOn_deriv.surjOn hy)

/-- `I(U'(x)) = x` for `x > 0`. -/
theorem inverseMarginal_deriv (hx : 0 < x) : inverseMarginal U (deriv U x) = x :=
  hU.bijOn_deriv.injOn (hU.inverseMarginal_pos (hU.deriv_pos hx)) hx
    (hU.deriv_inverseMarginal (hU.deriv_pos hx))

/-- The inverse marginal utility is a bijection of `(0, ∞)`. -/
theorem bijOn_inverseMarginal : BijOn (inverseMarginal U) (Ioi 0) (Ioi 0) :=
  ⟨fun _ hy ↦ hU.inverseMarginal_pos hy, fun a ha b hb h ↦ by
    rw [← hU.deriv_inverseMarginal ha, h, hU.deriv_inverseMarginal hb],
    fun x hx ↦ ⟨deriv U x, hU.deriv_pos hx, hU.inverseMarginal_deriv hx⟩⟩

/-- The inverse marginal utility is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_inverseMarginal : StrictAntiOn (inverseMarginal U) (Ioi 0) := by
  intro a ha b hb hab
  rw [← hU.strictAntiOn_deriv.lt_iff_gt (hU.inverseMarginal_pos ha) (hU.inverseMarginal_pos hb),
    hU.deriv_inverseMarginal ha, hU.deriv_inverseMarginal hb]
  exact hab

/-- The inverse marginal utility is continuous on `(0, ∞)`. -/
theorem continuousOn_inverseMarginal : ContinuousOn (inverseMarginal U) (Ioi 0) := fun y hy ↦ by
  have h := continuousAt_of_monotoneOn_of_image_mem_nhds
    (f := OrderDual.toDual ∘ inverseMarginal U) (s := Ioi 0) (a := y)
    (fun a ha b hb hab ↦ hU.strictAntiOn_inverseMarginal.antitoneOn ha hb hab)
    (Ioi_mem_nhds hy) (by
      have h2 : Ioi (0 : ℝ) ∈ 𝓝 (inverseMarginal U y) := Ioi_mem_nhds (hU.inverseMarginal_pos hy)
      rw [← hU.bijOn_inverseMarginal.image_eq] at h2
      exact h2)
  exact ContinuousAt.continuousWithinAt h

/-- `I(y) → ∞` as `y ↓ 0`. -/
theorem tendsto_inverseMarginal_zero : Tendsto (inverseMarginal U) (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 fun b ↦ ?_
  have hb : 0 < max b 1 := lt_max_of_lt_right one_pos
  filter_upwards [Ioo_mem_nhdsGT (hU.deriv_pos hb)] with y hy
  refine (le_max_left b 1).trans ?_
  rw [← hU.inverseMarginal_deriv hb]
  exact hU.strictAntiOn_inverseMarginal.antitoneOn hy.1 (hU.deriv_pos hb) hy.2.le

/-- `I(y) ↓ 0` as `y → ∞`. -/
theorem tendsto_inverseMarginal_atTop : Tendsto (inverseMarginal U) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with y hy using ha.trans (hU.inverseMarginal_pos hy)
  · filter_upwards [eventually_gt_atTop (deriv U a)] with y hy
    rw [← hU.inverseMarginal_deriv ha]
    exact hU.strictAntiOn_inverseMarginal (hU.deriv_pos ha) ((hU.deriv_pos ha).trans hy) hy
  · filter_upwards [eventually_gt_atTop 0] with y hy using hU.inverseMarginal_pos hy

/-- The conjugate is attained at the inverse marginal utility. -/
theorem utilityConjugate_eq (hy : 0 < y) :
    utilityConjugate U y = ((U (inverseMarginal U y) - inverseMarginal U y * y : ℝ) : EReal) := by
  refine le_antisymm (iSup₂_le fun x hx ↦ EReal.coe_le_coe_iff.2 ?_)
    (le_utilityConjugate (hU.inverseMarginal_pos hy) y)
  have h := hU.le_add_deriv_mul_sub (hU.inverseMarginal_pos hy) hx
  rw [hU.deriv_inverseMarginal hy] at h
  linarith

/-- The conjugate is finite at `y > 0`. -/
theorem utilityConjugate_ne_top (hy : 0 < y) : utilityConjugate U y ≠ ⊤ := by
  rw [hU.utilityConjugate_eq hy]
  exact EReal.coe_ne_top _

/-- The conjugate at `y > 0` is a real number. -/
theorem coe_toReal_utilityConjugate (hy : 0 < y) :
    ((utilityConjugate U y).toReal : EReal) = utilityConjugate U y :=
  EReal.coe_toReal (hU.utilityConjugate_ne_top hy) (utilityConjugate_ne_bot U y)

/-- `V(y) = U(I(y)) - I(y) y` for `y > 0`, as real numbers. -/
theorem toReal_utilityConjugate (hy : 0 < y) :
    (utilityConjugate U y).toReal = U (inverseMarginal U y) - inverseMarginal U y * y := by
  rw [hU.utilityConjugate_eq hy, EReal.toReal_coe]

/-- The inequality `U(x) - x y ≤ V(y)` is strict unless `y` is the marginal utility at `x`. -/
theorem lt_utilityConjugate (hx : 0 < x) (hy : deriv U x ≠ y) :
    ((U x - x * y : ℝ) : EReal) < utilityConjugate U y := by
  have hd : HasDerivAt (fun z ↦ U z - z * y) (deriv U x - y) x := by
    simpa using (hU.differentiableAt x hx).hasDerivAt.fun_sub ((hasDerivAt_id x).mul_const y)
  by_contra! h
  have hmax : IsLocalMax (fun z ↦ U z - z * y) x := by
    filter_upwards [lt_mem_nhds hx] with z hz
    exact EReal.coe_le_coe_iff.1 ((le_utilityConjugate hz y).trans h)
  exact hy (sub_eq_zero.1 (hmax.hasDerivAt_eq_zero hd))

/-- The tangent of the conjugate: `V(z) ≥ V(y) - I(y) (z - y)`. -/
theorem utilityConjugate_tangent_le (hy : 0 < y) (hz : 0 < z) :
    (utilityConjugate U y).toReal - inverseMarginal U y * (z - y) ≤
      (utilityConjugate U z).toReal := by
  have h := le_utilityConjugate (U := U) (hU.inverseMarginal_pos hy) z
  rw [← hU.coe_toReal_utilityConjugate hz, EReal.coe_le_coe_iff] at h
  rw [hU.toReal_utilityConjugate hy]
  linarith

/-- `V' = -I`. -/
theorem hasDerivAt_utilityConjugate (hy : 0 < y) :
    HasDerivAt (fun y ↦ (utilityConjugate U y).toReal) (-inverseMarginal U y) y := by
  have hI : ContinuousAt (inverseMarginal U) y :=
    hU.continuousOn_inverseMarginal.continuousAt (Ioi_mem_nhds hy)
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [lt_mem_nhds hy, hI (Metric.ball_mem_nhds _ hc)] with z hz hzI
  have h1 := hU.utilityConjugate_tangent_le hy hz
  have h2 := hU.utilityConjugate_tangent_le hz hy
  have h3 : |inverseMarginal U z - inverseMarginal U y| ≤ c := by
    simpa [Real.dist_eq] using (show dist _ _ < c from hzI).le
  rw [smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  calc _ ≤ (inverseMarginal U y - inverseMarginal U z) * (z - y) := by linarith
    _ ≤ |inverseMarginal U z - inverseMarginal U y| * |z - y| := by
        rw [abs_sub_comm, ← abs_mul]
        exact le_abs_self _
    _ ≤ c * |z - y| := mul_le_mul_of_nonneg_right h3 (abs_nonneg _)

/-- `V' = -I`, as an equation for the derivative. -/
theorem deriv_utilityConjugate (hy : 0 < y) :
    deriv (fun y ↦ (utilityConjugate U y).toReal) y = -inverseMarginal U y :=
  (hU.hasDerivAt_utilityConjugate hy).deriv

/-- The conjugate is continuously differentiable. -/
theorem contDiffOn_utilityConjugate :
    ContDiffOn ℝ 1 (fun y ↦ (utilityConjugate U y).toReal) (Ioi 0) := by
  rw [← zero_add 1, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi, contDiffOn_zero]
  exact ⟨fun _ hy ↦ (hU.hasDerivAt_utilityConjugate hy).differentiableAt.differentiableWithinAt,
    by simp, hU.continuousOn_inverseMarginal.neg.congr fun _ hy ↦ hU.deriv_utilityConjugate hy⟩

/-- The conjugate is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_utilityConjugate :
    StrictConvexOn ℝ (Ioi 0) (fun y ↦ (utilityConjugate U y).toReal) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Ioi 0)
    hU.contDiffOn_utilityConjugate.continuousOn ?_
  rw [interior_Ioi]
  intro a ha b hb hab
  rw [hU.deriv_utilityConjugate ha, hU.deriv_utilityConjugate hb]
  exact neg_lt_neg (hU.strictAntiOn_inverseMarginal ha hb hab)

/-- The conjugate is strictly decreasing on `[0, ∞)`, where `V(0) = sup U` may be `∞`. -/
theorem strictAntiOn_utilityConjugate : StrictAntiOn (utilityConjugate U) (Ici 0) := by
  intro y hy z hz hyz
  have hz' : 0 < z := (show 0 ≤ y from hy).trans_lt hyz
  rw [hU.utilityConjugate_eq hz']
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_)
    (le_utilityConjugate (hU.inverseMarginal_pos hz') y)
  have := mul_lt_mul_of_pos_left hyz (hU.inverseMarginal_pos hz')
  linarith

/-- **The utility is the conjugate of its conjugate.** -/
theorem eq_iInf_utilityConjugate (hx : 0 < x) :
    (U x : EReal) = ⨅ y ∈ Ioi (0 : ℝ), (utilityConjugate U y + ((x * y : ℝ) : EReal)) := by
  refine le_antisymm (le_iInf₂ fun y hy ↦ ?_) ?_
  · have h := le_utilityConjugate (U := U) hx y
    rw [← hU.coe_toReal_utilityConjugate hy, EReal.coe_le_coe_iff] at h
    rw [← hU.coe_toReal_utilityConjugate hy, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith
  · refine iInf₂_le_of_le (deriv U x) (hU.deriv_pos hx) ?_
    rw [hU.utilityConjugate_eq (hU.deriv_pos hx), hU.inverseMarginal_deriv hx, ← EReal.coe_add,
      EReal.coe_le_coe_iff]
    linarith

/-! ### Utility on the closed half-line -/

/-- The extended utility is a Borel function. -/
theorem measurable_extendedUtility : Measurable (extendedUtility U) :=
  (monotone_extendedUtility hU.strictMonoOn.monotoneOn).measurable

/-- The extended utility is concave where it is finite. -/
theorem le_extendedUtility_add {s t a b : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {p q : ℝ} (hp : (p : EReal) ≤ extendedUtility U s)
    (hq : (q : EReal) ≤ extendedUtility U t) :
    ((a * p + b * q : ℝ) : EReal) ≤ extendedUtility U (a * s + b * t) := by
  have key (y w : ℝ) (hy : 0 < y) (hw : utilityConjugate U y = (w : EReal)) :
      a * p + b * q ≤ w + (a * s + b * t) * y := by
    have h1 := hp.trans (extendedUtility_le_add hs y)
    have h2 := hq.trans (extendedUtility_le_add ht y)
    rw [hw, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
    calc a * p + b * q ≤ a * (w + s * y) + b * (w + t * y) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha.le) (mul_le_mul_of_nonneg_left h2 hb.le)
      _ = (a + b) * w + (a * s + b * t) * y := by ring
      _ = _ := by rw [hab, one_mul]
  rcases (add_nonneg (mul_nonneg ha.le hs) (mul_nonneg hb.le ht)).eq_or_lt with h0 | h0
  · have hs0 : s = 0 := by nlinarith [mul_nonneg ha.le hs, mul_nonneg hb.le ht]
    have ht0 : t = 0 := by nlinarith [mul_nonneg ha.le hs, mul_nonneg hb.le ht]
    subst hs0 ht0
    rw [mul_zero, mul_zero, add_zero]
    have h3 : a * p + b * q ≤ max p q := by
      calc a * p + b * q ≤ a * max p q + b * max p q :=
            add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
              (mul_le_mul_of_nonneg_left (le_max_right _ _) hb.le)
        _ = _ := by rw [← add_mul, hab, one_mul]
    refine (EReal.coe_le_coe_iff.2 h3).trans ?_
    rcases max_choice p q with h | h <;> rw [h] <;> assumption
  · have h1 := key _ _ (hU.deriv_pos h0) (hU.utilityConjugate_eq (hU.deriv_pos h0))
    rw [extendedUtility_of_pos U h0, EReal.coe_le_coe_iff]
    rw [hU.inverseMarginal_deriv h0] at h1
    linarith

/-- The conjugate is strictly convex on `[0, ∞)` where it is finite: if the value at a proper convex
combination of two points is not below the combination of the values, the points agree. -/
theorem eq_of_le_utilityConjugate_add {s t a b p q : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a)
    (hb : 0 < b) (hab : a + b = 1) (hp : utilityConjugate U s ≤ p) (hq : utilityConjugate U t ≤ q)
    (h : ((a * p + b * q : ℝ) : EReal) ≤ utilityConjugate U (a * s + b * t)) : s = t := by
  rcases (add_nonneg (mul_nonneg ha.le hs) (mul_nonneg hb.le ht)).eq_or_lt with h0 | h0
  · have hs0 : s = 0 := by nlinarith [mul_nonneg ha.le hs, mul_nonneg hb.le ht]
    have ht0 : t = 0 := by nlinarith [mul_nonneg ha.le hs, mul_nonneg hb.le ht]
    rw [hs0, ht0]
  by_contra hne
  set w := a * s + b * t with hw
  have hI := hU.inverseMarginal_pos h0
  have hsw : w ≠ s := fun h1 ↦ hne (by
    have h2 : b * (t - s) = 0 := by linear_combination hw.symm + h1 - s * hab
    linarith [(mul_eq_zero.1 h2).resolve_left hb.ne'])
  have h1 := (hU.lt_utilityConjugate (y := s) hI (by rwa [hU.deriv_inverseMarginal h0])).trans_le hp
  have h2 := (le_utilityConjugate (U := U) hI t).trans hq
  rw [hU.utilityConjugate_eq h0, EReal.coe_le_coe_iff] at h
  rw [EReal.coe_lt_coe_iff] at h1
  rw [EReal.coe_le_coe_iff] at h2
  have h3 := mul_lt_mul_of_pos_left h1 ha
  have h4 := mul_le_mul_of_nonneg_left h2 hb.le
  have h5 : a * (U (inverseMarginal U w) - inverseMarginal U w * s) +
      b * (U (inverseMarginal U w) - inverseMarginal U w * t) =
      U (inverseMarginal U w) - inverseMarginal U w * w := by
    linear_combination U (inverseMarginal U w) * hab + inverseMarginal U w * hw
  linarith

/-- For `x ≥ 0` and `y > 0` the inequality `U(x) ≤ V(y) + x y` is an equality only at
`x = I(y)`. -/
theorem eq_inverseMarginal_of_le (hx : 0 ≤ x) (hy : 0 < y)
    (h : utilityConjugate U y + ((x * y : ℝ) : EReal) ≤ extendedUtility U x) :
    x = inverseMarginal U y := by
  have hV := hU.coe_toReal_utilityConjugate hy
  rcases hx.eq_or_lt with rfl | hx
  · rw [zero_mul, EReal.coe_zero, add_zero] at h
    have h1 := extendedUtility_le_add (U := U) le_rfl (y + 1)
    rw [zero_mul, EReal.coe_zero, add_zero] at h1
    exact absurd (h.trans h1) (hU.strictAntiOn_utilityConjugate (mem_Ici.2 hy.le)
      (mem_Ici.2 (by linarith)) (lt_add_one y)).not_ge
  · by_contra hne
    have h1 : deriv U x ≠ y := fun h2 ↦ hne (by rw [← h2, hU.inverseMarginal_deriv hx])
    have h2 := hU.lt_utilityConjugate hx h1
    rw [extendedUtility_of_pos U hx] at h
    rw [← hV, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [← hV, EReal.coe_lt_coe_iff] at h2
    linarith

/-! ### Asymptotic elasticity -/

/-- An Inada utility which is not bounded above tends to `∞`. -/
theorem tendsto_atTop (h : ¬ BddAbove (U '' Ioi 0)) : Tendsto U atTop atTop := by
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  obtain ⟨_, ⟨a, ha, rfl⟩, hab⟩ := not_bddAbove_iff.1 h b
  filter_upwards [eventually_ge_atTop a] with x hx
  exact hab.le.trans (hU.strictMonoOn.monotoneOn ha ((show 0 < a from ha).trans_le hx) hx)

/-- If an Inada utility is bounded above, then `x U'(x) → 0` as `x → ∞`. -/
theorem tendsto_mul_deriv_atTop (h : BddAbove (U '' Ioi 0)) :
    Tendsto (fun x ↦ x * deriv U x) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with x hx
    exact ha.trans (mul_pos hx (hU.deriv_pos hx))
  · have hne : (U '' Ioi 0).Nonempty := ⟨_, mem_image_of_mem U (mem_Ioi.2 one_pos)⟩
    obtain ⟨_, ⟨b, hb, rfl⟩, hb2⟩ := exists_lt_of_lt_csSup hne
      (show sSup (U '' Ioi 0) - a / 2 < sSup (U '' Ioi 0) by linarith)
    filter_upwards [eventually_ge_atTop (2 * b)] with x hx
    have hb0 : 0 < b := hb
    have hx0 : 0 < x := by linarith
    have h1 := hU.le_add_deriv_mul_sub hx0 (half_pos hx0)
    have h2 := le_csSup h (mem_image_of_mem U (mem_Ioi.2 hx0))
    have h3 := hU.strictMonoOn.monotoneOn hb (mem_Ioi.2 (half_pos hx0)) (by linarith)
    linarith

/-- An Inada utility bounded above has asymptotic elasticity at most `0`. -/
theorem asymptoticElasticity_nonpos (h : BddAbove (U '' Ioi 0)) : asymptoticElasticity U ≤ 0 := by
  by_cases hpos : ∃ a, 0 < a ∧ 0 < U a
  · obtain ⟨a, ha, hUa⟩ := hpos
    have h1 : Tendsto (fun x ↦ (((x * deriv U x) / U a : ℝ) : EReal)) atTop (𝓝 0) := by
      have h2 := (hU.tendsto_mul_deriv_atTop h).div_const (U a)
      rw [zero_div] at h2
      exact (continuous_coe_real_ereal.tendsto 0).comp h2
    rw [← h1.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop a] with x hx
    have hx0 := ha.trans_le hx
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_left
      (mul_pos hx0 (hU.deriv_pos hx0)).le hUa (hU.strictMonoOn.monotoneOn ha hx0 hx))
  · push Not at hpos
    refine limsup_le_of_le (f := atTop) (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact EReal.coe_nonpos.2 (div_nonpos_of_nonneg_of_nonpos
      (mul_pos hx (hU.deriv_pos hx)).le (hpos x hx))

/-- An Inada utility that is positive somewhere has asymptotic elasticity in `[0, 1]`. -/
theorem asymptoticElasticity_mem_Icc (hx : 0 < x) (h : 0 < U x) :
    asymptoticElasticity U ∈ Icc 0 1 := by
  constructor
  · refine le_limsup_of_frequently_le (Eventually.frequently ?_)
    filter_upwards [eventually_ge_atTop x] with z hz
    have hz0 := hx.trans_le hz
    exact EReal.coe_nonneg.2 (div_nonneg (mul_pos hz0 (hU.deriv_pos hz0)).le
      (h.le.trans (hU.strictMonoOn.monotoneOn hx hz0 hz)))
  · by_cases hb : BddAbove (U '' Ioi 0)
    · exact (hU.asymptoticElasticity_nonpos hb).trans zero_le_one
    have ht := hU.tendsto_atTop hb
    have h1 : Tendsto (fun z ↦ ((1 + (|U 1| + deriv U 1) / U z : ℝ) : EReal)) atTop (𝓝 1) := by
      have h2 := (ht.const_div_atTop (|U 1| + deriv U 1)).const_add 1
      rw [add_zero] at h2
      exact (continuous_coe_real_ereal.tendsto 1).comp h2
    rw [← h1.limsup_eq]
    refine limsup_le_limsup ?_
    filter_upwards [eventually_ge_atTop 1, ht.eventually_gt_atTop 0] with z hz hUz
    have hz0 : 0 < z := one_pos.trans_le hz
    refine EReal.coe_le_coe_iff.2 ?_
    rw [div_le_iff₀ hUz, add_mul, div_mul_cancel₀ _ hUz.ne', one_mul]
    have h3 := hU.le_add_deriv_mul_sub hz0 one_pos
    have h4 := hU.strictAntiOn_deriv.antitoneOn (mem_Ioi.2 one_pos) hz0 hz
    have h5 := neg_abs_le (U 1)
    linarith

/-- An Inada utility that is positive somewhere and bounded above has asymptotic elasticity `0`. -/
theorem asymptoticElasticity_eq_zero (hx : 0 < x) (h : 0 < U x) (hb : BddAbove (U '' Ioi 0)) :
    asymptoticElasticity U = 0 :=
  (hU.asymptoticElasticity_nonpos hb).antisymm (hU.asymptoticElasticity_mem_Icc hx h).1

/-- **Asymptotic elasticity below one bounds the growth of the conjugate at `0`.** -/
theorem exists_utilityConjugate_mul_le (hAE : asymptoticElasticity U < 1) :
    ∃ μ ∈ Ioo (0 : ℝ) 1, ∃ A : ℝ, ∀ y, 0 < y → (utilityConjugate U (μ * y)).toReal ≤
      A + 2 * |(utilityConjugate U y).toReal| := by
  by_cases hb : BddAbove (U '' Ioi 0)
  · obtain ⟨b, hb⟩ := hb
    refine ⟨1 / 2, by norm_num, b, fun y hy ↦ ?_⟩
    have hy2 : 0 < 1 / 2 * y := by positivity
    have h1 := hb (mem_image_of_mem U (mem_Ioi.2 (hU.inverseMarginal_pos hy2)))
    have h2 := mul_pos (hU.inverseMarginal_pos hy2) hy2
    rw [hU.toReal_utilityConjugate hy2]
    linarith [abs_nonneg (utilityConjugate U y).toReal]
  obtain ⟨c, hc, hc1⟩ := EReal.lt_iff_exists_real_btwn.1 hAE
  have hc1 : c < 1 := EReal.coe_lt_coe_iff.1 hc1
  have hev := (eventually_lt_of_limsup_lt hc).and
    (((hU.tendsto_atTop hb).eventually_gt_atTop 0).and (eventually_gt_atTop 0))
  obtain ⟨a, ha⟩ := eventually_atTop.1 hev
  have ha0 : 0 < a := (ha a le_rfl).2.2
  -- the elasticity is at most `γ ∈ (0, 1)` from the wealth `a` on
  set γ := max c (1 / 2) with hγ
  have hγ0 : 0 < γ := lt_max_of_lt_right (by norm_num)
  have hγ1 : γ < 1 := max_lt hc1 (by norm_num)
  have hel (x : ℝ) (hx : a ≤ x) : x * deriv U x ≤ γ * U x := by
    obtain ⟨h1, h2, -⟩ := ha x hx
    have h3 := (div_lt_iff₀ h2).1 (EReal.coe_lt_coe_iff.1 h1)
    exact h3.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h2.le)
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hz (z : ℝ) (hz : 0 < z) (hza : z ≤ deriv U a) :
      (1 - γ) * (inverseMarginal U z * z) ≤ γ * (utilityConjugate U z).toReal := by
    have hI : a ≤ inverseMarginal U z := by
      rw [← hU.inverseMarginal_deriv ha0]
      exact hU.strictAntiOn_inverseMarginal.antitoneOn hz (hU.deriv_pos ha0) hza
    have h := hel _ hI
    rw [hU.deriv_inverseMarginal hz] at h
    rw [hU.toReal_utilityConjugate hz]
    linarith
  have hden : 0 < 1 + γ := by linarith
  refine ⟨2 * γ / (1 + γ), ⟨by positivity, by rw [div_lt_one hden]; linarith⟩,
    |(utilityConjugate U (deriv U a)).toReal|, fun y hy ↦ ?_⟩
  have hμ : 0 < 2 * γ / (1 + γ) := by positivity
  set μ := 2 * γ / (1 + γ) with hμd
  have hμy : 0 < μ * y := mul_pos hμ hy
  rcases le_total (μ * y) (deriv U a) with h | h
  · have h1 := hU.utilityConjugate_tangent_le hμy hy
    have h2 := hz _ hμy h
    have h3 : 1 - μ = μ * ((1 - γ) / (2 * γ)) := by
      rw [hμd]; field_simp; ring
    have h4 : inverseMarginal U (μ * y) * (y - μ * y) =
        (1 - γ) * (inverseMarginal U (μ * y) * (μ * y)) / (2 * γ) := by
      calc _ = inverseMarginal U (μ * y) * y * (1 - μ) := by ring
        _ = _ := by rw [h3]; ring
    have h5 : (1 - γ) * (inverseMarginal U (μ * y) * (μ * y)) / (2 * γ) ≤
        (utilityConjugate U (μ * y)).toReal / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    linarith [abs_nonneg (utilityConjugate U (deriv U a)).toReal,
      le_abs_self (utilityConjugate U y).toReal]
  · have h1 := EReal.toReal_le_toReal (antitone_utilityConjugate U h)
      (utilityConjugate_ne_bot U _) (hU.utilityConjugate_ne_top (hU.deriv_pos ha0))
    linarith [abs_nonneg (utilityConjugate U y).toReal,
      le_abs_self (utilityConjugate U (deriv U a)).toReal]

end IsInadaUtility

/-- Only the values on `(0, ∞)` matter for an Inada utility. -/
theorem IsInadaUtility.congr {f : ℝ → ℝ} (hU : IsInadaUtility U) (h : EqOn f U (Ioi 0)) :
    IsInadaUtility f := by
  have he (x : ℝ) (hx : 0 < x) : f =ᶠ[𝓝 x] U := h.eventuallyEq_of_mem (Ioi_mem_nhds hx)
  refine ⟨hU.strictConcaveOn.congr h.symm, fun x hx ↦
    (hU.differentiableAt x hx).congr_of_eventuallyEq (he x hx), ?_, ?_⟩
  · refine hU.tendsto_deriv_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx using ((he x hx).deriv_eq).symm
  · refine hU.tendsto_deriv_atTop.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx using ((he x hx).deriv_eq).symm

/-- The definition with all the customary properties. -/
theorem isInadaUtility_iff : IsInadaUtility U ↔ StrictMonoOn U (Ioi 0) ∧
    StrictConcaveOn ℝ (Ioi 0) U ∧ ContDiffOn ℝ 1 U (Ioi 0) ∧
    Tendsto (deriv U) (𝓝[>] 0) atTop ∧ Tendsto (deriv U) atTop (𝓝 0) :=
  ⟨fun h ↦ ⟨h.strictMonoOn, h.strictConcaveOn, h.contDiffOn, h.tendsto_deriv_zero,
    h.tendsto_deriv_atTop⟩, fun ⟨_, h1, h2, h3, h4⟩ ↦ ⟨h1, fun _ hx ↦
      (h2.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds hx), h3, h4⟩⟩

/-! ### Examples -/

/-- The logarithm is an Inada utility. -/
theorem isInadaUtility_log : IsInadaUtility Real.log where
  strictConcaveOn := strictConcaveOn_log_Ioi
  differentiableAt _ hx := Real.differentiableAt_log hx.ne'
  tendsto_deriv_zero := by simpa only [Real.deriv_log'] using tendsto_inv_nhdsGT_zero
  tendsto_deriv_atTop := by simpa only [Real.deriv_log'] using tendsto_inv_atTop_zero

/-- The inverse marginal utility of the logarithm is `1 / y`. -/
theorem inverseMarginal_log (hy : 0 < y) : inverseMarginal Real.log y = y⁻¹ := by
  simpa only [Real.deriv_log', inv_inv] using
    isInadaUtility_log.inverseMarginal_deriv (inv_pos.2 hy)

private theorem deriv_crraUtility {γ : ℝ} (hγ : γ ≠ 1) (hx : 0 < x) :
    deriv (crraUtility γ) x = x ^ (-γ) :=
  (hasDerivAt_crraUtility hγ hx.ne').deriv

/-- Utilities of constant relative risk aversion `γ > 0`, `γ ≠ 1`, are Inada utilities. -/
theorem isInadaUtility_crraUtility {γ : ℝ} (hγ : 0 < γ) (hγ1 : γ ≠ 1) :
    IsInadaUtility (crraUtility γ) where
  strictConcaveOn := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0) (fun x hx ↦
      (hasDerivAt_crraUtility hγ1 (ne_of_gt hx)).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro a ha b hb hab
    rw [deriv_crraUtility hγ1 ha, deriv_crraUtility hγ1 hb]
    exact Real.rpow_lt_rpow_of_neg ha hab (neg_lt_zero.2 hγ)
  differentiableAt _ hx := (hasDerivAt_crraUtility hγ1 hx.ne').differentiableAt
  tendsto_deriv_zero := (tendsto_rpow_neg_nhdsGT_zero (neg_lt_zero.2 hγ)).congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx using (deriv_crraUtility hγ1 hx).symm)
  tendsto_deriv_atTop := (tendsto_rpow_neg_atTop hγ).congr' (by
    filter_upwards [eventually_gt_atTop 0] with x hx using (deriv_crraUtility hγ1 hx).symm)

/-- The logarithm has asymptotic elasticity `0`. -/
theorem asymptoticElasticity_log : asymptoticElasticity Real.log = 0 := by
  have h : Tendsto (fun x ↦ ((x * deriv Real.log x / Real.log x : ℝ) : EReal)) atTop (𝓝 0) := by
    refine (continuous_coe_real_ereal.tendsto 0).comp ?_
    refine (Real.tendsto_log_atTop.inv_tendsto_atTop).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Real.deriv_log, mul_inv_cancel₀ hx.ne', one_div, Pi.inv_apply]
  exact h.limsup_eq

/-- The utility of constant relative risk aversion `γ ≠ 1` has asymptotic elasticity `1 - γ`. -/
theorem asymptoticElasticity_crraUtility {γ : ℝ} (hγ1 : γ ≠ 1) :
    asymptoticElasticity (crraUtility γ) = ((1 - γ : ℝ) : EReal) := by
  refine (tendsto_const_nhds.congr' ?_).limsup_eq
  filter_upwards [eventually_gt_atTop 0] with x hx
  have h1 : 1 - γ ≠ 0 := sub_ne_zero.2 hγ1.symm
  have h2 : (x ^ (1 - γ) : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have h3 : x * x ^ (-γ) = x ^ (1 - γ) := by
    rw [sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
  rw [deriv_crraUtility hγ1 hx, h3, crraUtility]
  field_simp

end MathFinLib
