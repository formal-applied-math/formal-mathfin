/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Choice.Utility.RobustUtilityDuality

/-!
# Optimal wealth in the utility duality between two polar sets

Let `C` and `D` be a dual pair of sets of random variables (`IsUtilityDualPair`), `U` an Inada
utility with conjugate `V` and inverse marginal utility `I`, `u` the primal and `v` the dual value
of `Choice/Utility/UtilityDuality`. Let `u` be finite at some positive wealth.

* **Duality.** `u` and `v` are conjugate to each other, also where they are infinite, and a finite
  `v(y)` is attained. This is the case of one prior in `Choice/Utility/RobustUtilityDuality`.
* **The dual optimiser.** `V` is strictly convex, so the optimiser of a finite `v(y)` is unique and
  `v` is strictly convex. The positive element of `D` cannot be dropped here: for `C` all
  nonnegative random variables and `D` the null ones, a bounded `U` has the constant dual value
  `V(0) = sup U`.
* **The primal value.** `u` is continuously differentiable with positive derivative, and
  `u'(0+) = ∞`. The derivative exists because two supergradients of `u` at `x` would make `v` affine
  between them, against its strict convexity.
* **The candidate.** Let `y = u'(x)` and let `h` be the dual optimiser at `y`. Then `h` is positive
  and `X = I(y h)` belongs to `x C`: move from `y h` to `y h + t y k` for `k ∈ D`, use
  `v(y + t y) ≥ u(x) - x (y + t y)` and let `t` tend to zero.
* **The optimisers.** If `v` is finite everywhere, one can also move from `y h` towards `z k`, for
  the optimiser `k` at a small level `z`. This gives `E[X h] ≥ x`, so `E[X y h] = x y`,
  `E[U(X)] = u(x)`, and `X / x` is the only primal optimiser. Then `u` is itself an Inada utility.
* **Asymptotic elasticity.** If `AE(U) < 1`, then `v(μ y)` is finite with `v(y)` for some `μ < 1`.
  So `v` is finite everywhere. This is the only use of the condition.

## Main results

* `IsUtilityDualPair.dualUtilityValue_eq_iSup`, `IsUtilityDualPair.primalUtilityValue_eq_iInf`: each
  of the two values is the conjugate of the other.
* `IsUtilityDualPair.primalUtilityValue_lt_top`, `IsUtilityDualPair.concaveOn_primalUtilityValue`:
  if the primal value is finite at one positive wealth, it is so at all, and concave.
* `IsUtilityDualPair.exists_dual_optimiser`: a finite dual value has a unique optimiser.
* `IsUtilityDualPair.strictConvexOn_dualUtilityValue`: the dual value is strictly convex where it is
  finite.
* `IsUtilityDualPair.contDiffOn_primalUtilityValue`: the primal value is continuously
  differentiable.
* `IsUtilityDualPair.exists_forall_dualUtilityValue_lt_top`: the dual value is finite for all large
  `y`.
* `IsUtilityDualPair.exists_optimisers`: both optimisers and the relations between them, if the dual
  value is finite everywhere.
* `IsUtilityDualPair.isInadaUtility_primalUtilityValue_iff`: the primal value is an Inada utility
  exactly if the dual value is finite everywhere.
* `IsUtilityDualPair.hasDerivAt_dualUtilityValue`: `-v'(y) = E[I(y h) h]`.
* `IsUtilityDualPair.tendsto_deriv_dualUtilityValue_zero`,
  `IsUtilityDualPair.tendsto_deriv_dualUtilityValue_atTop`: `v'(0+) = -∞` and `v'(∞) = 0`, if the
  dual value is finite everywhere.
* `IsUtilityDualPair.dualUtilityValue_lt_top`: the dual value is finite everywhere if `AE(U) < 1`.
* `IsUtilityDualPair.exists_optimisers_of_asymptoticElasticity_lt_one`: the optimisers if
  `AE(U) < 1`.

## References

* [D. Kramkov and W. Schachermayer, *The asymptotic elasticity of utility functions and optimal
  investment in incomplete markets*][KramkovSchachermayer1999], section 3
* [D. Kramkov and W. Schachermayer, *Necessary and sufficient conditions in the problem of optimal
  investment in incomplete markets*][KramkovSchachermayer2003]

## Tags

utility maximisation, optimal wealth, incomplete market, convex duality, asymptotic elasticity,
marginal utility, MSC 91G10, MSC 91B16, MSC 90C25, JEL G11
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {C D : Set (Ω → ℝ)} {U : ℝ → ℝ}
  {x y : ℝ}

namespace IsUtilityDualPair

variable [IsProbabilityMeasure P] (hCD : IsUtilityDualPair P C D) (hU : IsInadaUtility U)
  {g h k : Ω → ℝ}
include hCD hU

/-! ### Duality for one prior

The case of the set of priors `{P}` in the results of `Choice/Utility/RobustUtilityDuality`. -/

/-- **The dual value is the conjugate of the primal value.** No finiteness is assumed. -/
theorem dualUtilityValue_eq_iSup (hy : 0 < y) : dualUtilityValue P U D y =
    ⨆ x ∈ Ioi (0 : ℝ), (primalUtilityValue P U C x - ((x * y : ℝ) : EReal)) := by
  simpa [← hCD.right] using (isPriorSet_singleton P).robustDualValue_eq_iSup hCD hU hy

/-- **The primal value is the conjugate of the dual value.** No finiteness is assumed. -/
theorem primalUtilityValue_eq_iInf (hx : 0 < x) : primalUtilityValue P U C x =
    ⨅ y ∈ Ioi (0 : ℝ), (dualUtilityValue P U D y + ((x * y : ℝ) : EReal)) := by
  simpa [← hCD.right] using (isPriorSet_singleton P).robustUtilityValue_eq_iInf hCD hU hx

/-- The primal value is finite at every positive wealth if it is so at one. -/
theorem primalUtilityValue_lt_top (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) : primalUtilityValue P U C x < ⊤ := by
  simpa using (isPriorSet_singleton P).robustUtilityValue_lt_top hCD hU (by simpa using hfin) hx

/-- If the primal value is finite somewhere, it is a real number at every `x > 0`. -/
theorem coe_toReal_primalUtilityValue (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) :
    ((primalUtilityValue P U C x).toReal : EReal) = primalUtilityValue P U C x :=
  EReal.coe_toReal (hCD.primalUtilityValue_lt_top hU hfin hx).ne
    (hCD.bot_lt_primalUtilityValue hx).ne'

/-- If the primal value is finite somewhere, it is concave on `(0, ∞)`. -/
theorem concaveOn_primalUtilityValue (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) :
    ConcaveOn ℝ (Ioi 0) fun x ↦ (primalUtilityValue P U C x).toReal := by
  simpa using (isPriorSet_singleton P).concaveOn_robustUtilityValue hCD hU (by simpa using hfin)

private theorem supergradient_pos (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) {p : ℝ}
    (hp : IsSupergradient (fun x ↦ (primalUtilityValue P U C x).toReal) x p) : 0 < p :=
  (isPriorSet_singleton P).pos_of_isSupergradient hCD hU (by simpa using hfin) hx
    (by simpa using hp)

/-- At a supergradient `p` of the primal value at `x`, `v(p) = u(x) - x p`. -/
private theorem dual_eq_of_supergradient (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) {p : ℝ}
    (hp : IsSupergradient (fun x ↦ (primalUtilityValue P U C x).toReal) x p) :
    dualUtilityValue P U D p = (((primalUtilityValue P U C x).toReal - x * p : ℝ) : EReal) := by
  simpa [← hCD.right] using (isPriorSet_singleton P).robustDualValue_eq_of_isSupergradient hCD hU
    (by simpa using hfin) hx (by simpa using hp)

/-- A finite dual value is attained. -/
theorem exists_dual_attained (hy : 0 < y) (hv : dualUtilityValue P U D y < ⊤) :
    ∃ h ∈ D, ∃ φ : Ω → ℝ, Integrable φ P ∧ (∀ᵐ ω ∂P, utilityConjugate U (y * h ω) = φ ω) ∧
      dualUtilityValue P U D y = ((∫ ω, φ ω ∂P : ℝ) : EReal) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y := by
  obtain ⟨h, hh, heq⟩ : ∃ h ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) =
      dualUtilityValue P U D y := by
    simpa [← hCD.right] using (isPriorSet_singleton P).exists_robustDualValue_eq hCD hU hy
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hCD.exists_integrable_dual hh (heq ▸ hv.ne)
  exact ⟨h, hh, φ, hφ, hφ1, heq ▸ hφ2, heq⟩

/-! ### The dual optimiser -/

omit hU in
/-- An integrable upper bound of `V(y h)` whose mean is not above the dual value is `V(y h)`. -/
private theorem utilityConjugate_ae_eq (hh : h ∈ D) {ψ : Ω → ℝ} (hψ : Integrable ψ P)
    (hle : ∀ᵐ ω ∂P, utilityConjugate U (y * h ω) ≤ ψ ω)
    (hv : ((∫ ω, ψ ω ∂P : ℝ) : EReal) ≤ dualUtilityValue P U D y) :
    ∀ᵐ ω ∂P, utilityConjugate U (y * h ω) = ψ ω := by
  have h1 : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) ≤
      ((∫ ω, ψ ω ∂P : ℝ) : EReal) := by
    rw [← erealIntegral_coe hψ]
    exact erealIntegral_mono hle
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hCD.exists_integrable_dual hh
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) h1)
  have h2 : φ ≤ᵐ[P] ψ := by
    filter_upwards [hle, hφ1] with ω h3 h4
    rwa [h4, EReal.coe_le_coe_iff] at h3
  have h3 : ∫ ω, φ ω ∂P = ∫ ω, ψ ω ∂P := by
    refine le_antisymm (integral_mono_ae hφ hψ h2) ?_
    rw [← EReal.coe_le_coe_iff, ← hφ2]
    exact hv.trans (dualUtilityValue_le hh y)
  filter_upwards [hφ1, (integral_eq_iff_of_ae_le hφ hψ h2).1 h3] with ω h4 h5
  rw [h4, h5]

/-- Two dual problems with a value at the combined point not below the combination of their values
have the same optimal `y h`. -/
private theorem dual_ae_eq {y₁ y₂ s t : ℝ} {h₁ h₂ φ₁ φ₂ : Ω → ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hs : 0 < s) (ht : 0 < t) (hst : s + t = 1) (hh₁ : h₁ ∈ D) (hh₂ : h₂ ∈ D)
    (hφ₁ : Integrable φ₁ P) (hφ₂ : Integrable φ₂ P)
    (hV₁ : ∀ᵐ ω ∂P, utilityConjugate U (y₁ * h₁ ω) = φ₁ ω)
    (hV₂ : ∀ᵐ ω ∂P, utilityConjugate U (y₂ * h₂ ω) = φ₂ ω)
    (hv : ((s * ∫ ω, φ₁ ω ∂P + t * ∫ ω, φ₂ ω ∂P : ℝ) : EReal) ≤
      dualUtilityValue P U D (s * y₁ + t * y₂)) :
    ∀ᵐ ω ∂P, y₁ * h₁ ω = y₂ * h₂ ω := by
  have hw : 0 < s * y₁ + t * y₂ := by positivity
  have hmem := hCD.isConvexSolidClosed_right.convex.add_div_mem hh₁ hh₂ (mul_pos hs hy₁).le
    (mul_pos ht hy₂).le hw
  have hval (ω) : (s * y₁ + t * y₂) * ((s * y₁ * h₁ ω + t * y₂ * h₂ ω) / (s * y₁ + t * y₂)) =
      s * (y₁ * h₁ ω) + t * (y₂ * h₂ ω) := by
    rw [mul_div_cancel₀ _ hw.ne']
    ring
  have h1 := hCD.utilityConjugate_ae_eq (y := s * y₁ + t * y₂) hmem
    (ψ := fun ω ↦ s * φ₁ ω + t * φ₂ ω) ((hφ₁.const_mul s).add (hφ₂.const_mul t)) (by
      filter_upwards [hV₁, hV₂] with ω h1 h2
      rw [hval]
      exact utilityConjugate_add_le hs.le ht.le hst h1.le h2.le) (by
      rwa [integral_add (hφ₁.const_mul s) (hφ₂.const_mul t), integral_const_mul,
        integral_const_mul])
  filter_upwards [h1, hV₁, hV₂, (hCD.right_subset hh₁).2, (hCD.right_subset hh₂).2]
    with ω h2 h3 h4 h5 h6
  rw [hval] at h2
  exact hU.eq_of_le_utilityConjugate_add (mul_nonneg hy₁.le h5) (mul_nonneg hy₂.le h6) hs ht hst
    h3.le h4.le h2.ge

/-- **The dual optimiser.** A finite dual value is attained by an element of `D`, unique up to
almost sure equality. -/
theorem exists_dual_optimiser (hy : 0 < y) (hv : dualUtilityValue P U D y < ⊤) :
    ∃ h ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y ∧
      ∀ h' ∈ D, erealIntegral P (fun ω ↦ utilityConjugate U (y * h' ω)) =
        dualUtilityValue P U D y → h' =ᵐ[P] h := by
  obtain ⟨h, hh, φ, hφ, hφ1, hφ2, heq⟩ := hCD.exists_dual_attained hU hy hv
  refine ⟨h, hh, heq, fun k hk hk1 ↦ ?_⟩
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hCD.exists_integrable_dual hk (hk1 ▸ hv.ne)
  have hhalf : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have h1 := hCD.dual_ae_eq hU (s := 1 / 2) (t := 1 / 2) hy hy (by norm_num) (by norm_num) hhalf
    hk hh hψ hφ hψ1 hφ1 (by
      rw [← add_mul, hhalf, one_mul, hφ2, EReal.coe_le_coe_iff]
      rw [hk1, hφ2, EReal.coe_eq_coe_iff] at hψ2
      rw [← hψ2]
      linarith)
  filter_upwards [h1] with ω hω using mul_left_cancel₀ hy.ne' hω

/-- The dual value is strictly decreasing where it is finite. -/
theorem dualUtilityValue_lt_of_lt {z : ℝ} (hy : 0 < y) (hv : dualUtilityValue P U D y < ⊤)
    (hyz : y < z) : dualUtilityValue P U D z < dualUtilityValue P U D y := by
  obtain ⟨h, hh, φ, hφ, hφ1, hφ2, heq⟩ := hCD.exists_dual_attained hU hy hv
  by_contra! hle
  rw [hφ2] at hle
  -- raising `y` to `z` changes nothing, so the optimiser is zero
  have h1 := hCD.utilityConjugate_ae_eq (y := z) hh hφ (by
    filter_upwards [hφ1, (hCD.right_subset hh).2] with ω h1 h2
    rw [← h1]
    exact antitone_utilityConjugate U (mul_le_mul_of_nonneg_right hyz.le h2)) hle
  have h0 : ∀ᵐ ω ∂P, h ω = 0 := by
    filter_upwards [h1, hφ1, (hCD.right_subset hh).2] with ω h1 h2 h3
    by_contra hne
    have hpos : 0 < h ω := lt_of_le_of_ne h3 (Ne.symm hne)
    exact (hU.strictAntiOn_utilityConjugate (mem_Ici.2 (mul_pos hy hpos).le)
      (mem_Ici.2 (mul_pos (hy.trans hyz) hpos).le)
      (mul_lt_mul_of_pos_right hyz hpos)).ne (h1.trans h2.symm)
  -- then a positive element of `D` does better
  obtain ⟨k, hk, hkpos⟩ := hCD.exists_pos
  have hφ0 : ∀ᵐ ω ∂P, utilityConjugate U 0 = φ ω := by
    filter_upwards [h0, hφ1] with ω h2 h3
    rw [← h3, h2, mul_zero]
  have h4 := hCD.utilityConjugate_ae_eq (y := y) hk hφ (by
    filter_upwards [hφ0, hkpos] with ω h2 h3
    rw [← h2]
    exact antitone_utilityConjugate U (mul_pos hy h3).le) hφ2.ge
  obtain ⟨ω, h5, h6, h7⟩ := (h4.and (hφ0.and hkpos)).exists
  exact (hU.strictAntiOn_utilityConjugate (mem_Ici.2 le_rfl) (mem_Ici.2 (mul_pos hy h7).le)
    (mul_pos hy h7)).ne (h5.trans h6.symm)

/-- The dual value is strictly convex where it is finite. -/
theorem strictConvexOn_dualUtilityValue : StrictConvexOn ℝ
    {y | 0 < y ∧ dualUtilityValue P U D y < ⊤} (fun y ↦ (dualUtilityValue P U D y).toReal) := by
  have key (y₁ y₂ s t : ℝ) (hy₁ : 0 < y₁) (hv₁ : dualUtilityValue P U D y₁ < ⊤) (hy₂ : 0 < y₂)
      (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : 0 < s * y₁ + t * y₂ := by
    rcases hs.eq_or_lt with rfl | hs
    · rw [zero_add] at hst
      simp [hst, hy₂]
    · exact add_pos_of_pos_of_nonneg (mul_pos hs hy₁) (mul_nonneg ht hy₂.le)
  refine ⟨?_, ?_⟩
  · rintro y₁ ⟨hy₁, hv₁⟩ y₂ ⟨hy₂, hv₂⟩ s t hs ht hst
    refine ⟨key y₁ y₂ s t hy₁ hv₁ hy₂ hs ht hst, ?_⟩
    rcases le_total y₁ y₂ with h | h
    · refine (hCD.antitone_dualUtilityValue ?_).trans_lt hv₁
      calc y₁ = s * y₁ + t * y₁ := by rw [← add_mul, hst, one_mul]
        _ ≤ s * y₁ + t * y₂ := by gcongr
    · refine (hCD.antitone_dualUtilityValue ?_).trans_lt hv₂
      calc y₂ = s * y₂ + t * y₂ := by rw [← add_mul, hst, one_mul]
        _ ≤ s * y₁ + t * y₂ := by gcongr
  · rintro y₁ ⟨hy₁, hv₁⟩ y₂ ⟨hy₂, hv₂⟩ hne s t hs ht hst
    obtain ⟨h₁, hh₁, φ₁, hφ₁, hφ₁1, hφ₁2, -⟩ := hCD.exists_dual_attained hU hy₁ hv₁
    obtain ⟨h₂, hh₂, φ₂, hφ₂, hφ₂1, hφ₂2, -⟩ := hCD.exists_dual_attained hU hy₂ hv₂
    simp only [smul_eq_mul]
    by_contra! hle
    rw [hφ₁2, hφ₂2, EReal.toReal_coe, EReal.toReal_coe] at hle
    have h1 := hCD.dual_ae_eq hU hy₁ hy₂ hs ht hst hh₁ hh₂ hφ₁ hφ₂ hφ₁1 hφ₂1
      ((EReal.coe_le_coe_iff.2 hle).trans (EReal.coe_toReal_le
        (hCD.bot_lt_dualUtilityValue (key y₁ y₂ s t hy₁ hv₁ hy₂ hs.le ht.le hst)).ne'))
    have h2 : dualUtilityValue P U D y₁ = dualUtilityValue P U D y₂ := by
      rw [hφ₁2, hφ₂2, EReal.coe_eq_coe_iff]
      refine integral_congr_ae ?_
      filter_upwards [h1, hφ₁1, hφ₂1] with ω h3 h4 h5
      rw [← EReal.coe_eq_coe_iff, ← h4, ← h5, h3]
    rcases lt_or_gt_of_ne hne with h | h
    · exact (hCD.dualUtilityValue_lt_of_lt hU hy₁ hv₁ h).ne h2.symm
    · exact (hCD.dualUtilityValue_lt_of_lt hU hy₂ hv₂ h).ne h2

/-! ### The primal value as a function of wealth -/

/-- The dual value is finite for all large `y`. -/
theorem exists_forall_dualUtilityValue_lt_top
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) :
    ∃ y₀, 0 < y₀ ∧ ∀ y, y₀ ≤ y → dualUtilityValue P U D y < ⊤ := by
  obtain ⟨p, hp⟩ := exists_isSupergradient (hCD.concaveOn_primalUtilityValue hU hfin) one_pos
  refine ⟨p, hCD.supergradient_pos hU hfin one_pos hp,
    fun y hy ↦ (hCD.antitone_dualUtilityValue hy).trans_lt ?_⟩
  rw [hCD.dual_eq_of_supergradient hU hfin one_pos hp]
  exact EReal.coe_lt_top _

private theorem differentiableAt_primal
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hx : 0 < x) :
    DifferentiableAt ℝ (fun x ↦ (primalUtilityValue P U C x).toReal) x := by
  refine differentiableAt_of_forall_isSupergradient_eq (hCD.concaveOn_primalUtilityValue hU hfin) hx
    fun p q hp hq ↦ ?_
  have hp0 := hCD.supergradient_pos hU hfin hx hp
  have hq0 := hCD.supergradient_pos hU hfin hx hq
  by_contra hne
  -- between two supergradients the dual value would be affine
  have hm : IsSupergradient (fun x ↦ (primalUtilityValue P U C x).toReal) x
      (1 / 2 * p + 1 / 2 * q) := fun z hz ↦ by
    linarith [hp z hz, hq z hz]
  have h1 := hCD.dual_eq_of_supergradient hU hfin hx hp
  have h2 := hCD.dual_eq_of_supergradient hU hfin hx hq
  have h3 := hCD.dual_eq_of_supergradient hU hfin hx hm
  have hp1 : p ∈ {y | 0 < y ∧ dualUtilityValue P U D y < ⊤} := ⟨hp0, h1 ▸ EReal.coe_lt_top _⟩
  have hq1 : q ∈ {y | 0 < y ∧ dualUtilityValue P U D y < ⊤} := ⟨hq0, h2 ▸ EReal.coe_lt_top _⟩
  have h4 := (hCD.strictConvexOn_dualUtilityValue hU).2 hp1 hq1 hne
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h4
  rw [h1, h2, h3, EReal.toReal_coe, EReal.toReal_coe, EReal.toReal_coe] at h4
  linarith

/-- The primal value is continuously differentiable. -/
theorem contDiffOn_primalUtilityValue (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) :
    ContDiffOn ℝ 1 (fun x ↦ (primalUtilityValue P U C x).toReal) (Ioi 0) :=
  (hCD.concaveOn_primalUtilityValue hU hfin).contDiffOn_one isOpen_Ioi
    fun _ hx ↦ hCD.differentiableAt_primal hU hfin hx

/-- The marginal value of wealth is positive. -/
theorem deriv_primalUtilityValue_pos (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) : 0 < deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x :=
  hCD.supergradient_pos hU hfin hx (isSupergradient_deriv
    (hCD.concaveOn_primalUtilityValue hU hfin) hx (hCD.differentiableAt_primal hU hfin hx))

/-- At the marginal value `y = u'(x)` of wealth, `v(y) = u(x) - x y`. -/
theorem dualUtilityValue_deriv (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) :
    dualUtilityValue P U D y = (((primalUtilityValue P U C x).toReal - x * y : ℝ) : EReal) := by
  subst hy
  exact hCD.dual_eq_of_supergradient hU hfin hx (isSupergradient_deriv
    (hCD.concaveOn_primalUtilityValue hU hfin) hx (hCD.differentiableAt_primal hU hfin hx))

/-- The marginal value of wealth is infinite at zero wealth. -/
theorem tendsto_deriv_primalUtilityValue_zero
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) :
    Tendsto (deriv fun x ↦ (primalUtilityValue P U C x).toReal) (𝓝[>] 0) atTop := by
  set u := fun x ↦ (primalUtilityValue P U C x).toReal with hu
  have hc := hCD.concaveOn_primalUtilityValue hU hfin
  have hdiff := fun x (hx : 0 < x) ↦ hCD.differentiableAt_primal hU hfin hx
  have hanti := hc.antitoneOn_deriv hdiff
  refine Filter.tendsto_atTop.2 fun b ↦ ?_
  have hex : ∃ x, 0 < x ∧ b ≤ deriv u x := by
    by_contra! hlt
    -- then `v` is constant above `b`
    obtain ⟨y₀, hy₀, hv⟩ := hCD.exists_forall_dualUtilityValue_lt_top hU hfin
    set p := max y₀ b with hp
    have hp0 : 0 < p := lt_max_of_lt_left hy₀
    have hvp := hv p (le_max_left _ _)
    have h1 := hCD.dualUtilityValue_lt_of_lt hU hp0 hvp (lt_add_one p)
    have hvq := hv (p + 1) ((le_max_left _ _).trans (by linarith))
    have hq0 : 0 < p + 1 := by linarith
    refine h1.not_ge ?_
    rw [hCD.dualUtilityValue_eq_iSup hU hp0]
    refine iSup₂_le fun z hz ↦ ?_
    have hz : 0 < z := hz
    rw [← hCD.coe_toReal_primalUtilityValue hU hfin hz, ← EReal.coe_sub,
      ← hCD.coe_toReal_dualUtilityValue hq0 hvq, EReal.coe_le_coe_iff]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set w := min z ε with hw
    have hw0 : 0 < w := lt_min hz hε
    have h2 : u z ≤ u w + deriv u w * (z - w) :=
      hc.le_add_deriv_mul_sub hw0 hz (hdiff w hw0)
    have h3 : deriv u w ≤ p := (hlt w hw0).le.trans (le_max_right _ _)
    have h4 : ((u w - w * (p + 1) : ℝ) : EReal) ≤ dualUtilityValue P U D (p + 1) := by
      rw [hCD.dualUtilityValue_eq_iSup hU hq0]
      refine le_iSup₂_of_le w hw0 ?_
      rw [EReal.coe_sub, hu, hCD.coe_toReal_primalUtilityValue hU hfin hw0]
    rw [← hCD.coe_toReal_dualUtilityValue hq0 hvq, EReal.coe_le_coe_iff] at h4
    have h5 : w ≤ ε := min_le_right _ _
    have h6 := mul_le_mul_of_nonneg_right h3 (sub_nonneg.2 (min_le_left z ε))
    change u z - z * p ≤ _
    rw [← hw] at h6
    linarith
  obtain ⟨x, hx, hbx⟩ := hex
  filter_upwards [Ioo_mem_nhdsGT hx] with z hz
  exact hbx.trans (hanti hz.1 hx hz.2.le)

/-! ### The optimisers -/

/-- Moving outward from the dual optimiser `h` at `y = u'(x)` along `k`: the wealth
`I(y h + t y k)` costs at most `x` under `k`. -/
private theorem lintegral_outward_le (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y)
    (hk : k ∈ D) (hpos : ∀ᵐ ω ∂P, 0 < h ω ∨ 0 < k ω) {t : ℝ} (ht : 0 < t) :
    ∫⁻ ω, ENNReal.ofReal (inverseMarginal U (y * h ω + t * (y * k ω)) * k ω) ∂P ≤
      ENNReal.ofReal x := by
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hvy := hCD.dualUtilityValue_deriv hU hfin hx hy
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hCD.exists_integrable_dual hh (hopt ▸ hvy ▸ EReal.coe_ne_top _)
  rw [hopt, hvy, EReal.coe_eq_coe_iff] at hφ2
  set w := y + t * y with hw
  have hw0 : 0 < w := by positivity
  set m : Ω → ℝ := fun ω ↦ (y * h ω + t * y * k ω) / (y + t * y) with hm
  have hmD : m ∈ D := hCD.isConvexSolidClosed_right.convex.add_div_mem hh hk hy0.le
    (mul_pos ht hy0).le hw0
  have hwm (ω) : w * m ω = y * h ω + t * (y * k ω) := by
    rw [hm]
    dsimp only
    rw [mul_div_cancel₀ _ hw0.ne', mul_assoc]
  have hle : erealIntegral P (fun ω ↦ utilityConjugate U (w * m ω)) ≤
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) := by
    refine erealIntegral_mono ?_
    filter_upwards [(hCD.right_subset hk).2] with ω hω
    have h1 : 0 ≤ t * (y * k ω) := mul_nonneg ht.le (mul_nonneg hy0.le hω)
    rw [hwm]
    exact antitone_utilityConjugate U (by linarith)
  obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hCD.exists_integrable_dual hmD
    (ne_top_of_le_ne_top (hopt ▸ hvy ▸ EReal.coe_ne_top _) hle)
  have hlow : (primalUtilityValue P U C x).toReal - x * w ≤ ∫ ω, ψ ω ∂P := by
    have h1 := (hCD.primalUtilityValue_le_add (U := U) hx hw0).trans
      (add_le_add_left (dualUtilityValue_le hmD w) _)
    rw [hψ2, ← hCD.coe_toReal_primalUtilityValue hU hfin hx, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    linarith
  have hty : 0 < t * y := mul_pos ht hy0
  have hptw : ∀ᵐ ω ∂P, 0 ≤ inverseMarginal U (y * h ω + t * (y * k ω)) * k ω ∧
      inverseMarginal U (y * h ω + t * (y * k ω)) * k ω ≤ (φ ω - ψ ω) / (t * y) := by
    filter_upwards [hpos, (hCD.right_subset hh).2, (hCD.right_subset hk).2, hφ1, hψ1]
      with ω h1 h2 h3 h4 h5
    have h2 : 0 ≤ h ω := h2
    have h3 : 0 ≤ k ω := h3
    have hz : 0 < y * h ω + t * (y * k ω) := by
      rcases h1 with h1 | h1
      · exact add_pos_of_pos_of_nonneg (mul_pos hy0 h1) (by positivity)
      · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)
    have hI := hU.inverseMarginal_pos hz
    refine ⟨mul_nonneg hI.le h3, ?_⟩
    rw [hwm, hU.utilityConjugate_eq hz, EReal.coe_eq_coe_iff] at h5
    have h6 := le_utilityConjugate (U := U) hI (y * h ω)
    rw [h4, EReal.coe_le_coe_iff] at h6
    rw [le_div_iff₀ hty, ← h5]
    linarith
  have hi : Integrable (fun ω ↦ (φ ω - ψ ω) / (t * y)) P := (hφ.sub hψ).div_const _
  calc _ ≤ ∫⁻ ω, ENNReal.ofReal ((φ ω - ψ ω) / (t * y)) ∂P :=
        lintegral_mono_ae (hptw.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.2)
    _ = ENNReal.ofReal ((∫ ω, φ ω ∂P - ∫ ω, ψ ω ∂P) / (t * y)) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hi (hptw.mono fun ω hω ↦ hω.1.trans hω.2),
          integral_div, integral_sub hφ hψ]
    _ ≤ ENNReal.ofReal x := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_le_iff₀ hty, ← hφ2]
        rw [hw] at hlow
        linarith

/-- The dual optimiser at the marginal value of a wealth `x > 0` is almost surely positive. -/
theorem dual_optimiser_pos (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y) :
    ∀ᵐ ω ∂P, 0 < h ω := by
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  obtain ⟨k, hk, hkpos⟩ := hCD.exists_pos
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht0 (n) : 0 < t n := Nat.one_div_pos_of_nat
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hm (n) : AEMeasurable (fun ω ↦ ENNReal.ofReal
      (inverseMarginal U (y * h ω + t n * (y * k ω)) * k ω)) P := by
    refine ((hU.aemeasurable_inverseMarginal (((hCD.right_subset hh).1.const_mul y).add
      (((hCD.right_subset hk).1.const_mul y).const_mul (t n))) ?_).mul
      (hCD.right_subset hk).1).ennreal_ofReal
    filter_upwards [(hCD.right_subset hh).2, hkpos] with ω h1 h2
    exact add_pos_of_nonneg_of_pos (mul_nonneg hy0.le h1) (mul_pos (ht0 n) (mul_pos hy0 h2))
  have hlim : ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal
      (inverseMarginal U (y * h ω + t n * (y * k ω)) * k ω)) atTop ∂P ≤ ENNReal.ofReal x := by
    refine (lintegral_liminf_le' hm).trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hCD.lintegral_outward_le hU hfin hx hy hh hopt hk
      (hkpos.mono fun _ ↦ Or.inr) (ht0 n))
  filter_upwards [ae_lt_top' (.liminf hm) (hlim.trans_lt ENNReal.ofReal_lt_top).ne,
    (hCD.right_subset hh).2, hkpos] with ω h1 h2 h3
  refine lt_of_le_of_ne h2 fun h0 ↦ h1.ne ?_
  have h0 : h ω = 0 := h0.symm
  have h4 : Tendsto (fun n ↦ t n * (y * k ω)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n ↦ mul_pos (ht0 n) (mul_pos hy0 h3)⟩
    simpa using ht.mul_const (y * k ω)
  have h5 := (hU.tendsto_inverseMarginal_zero.comp h4).atTop_mul_const h3
  simp only [h0, mul_zero, zero_add]
  exact (ENNReal.tendsto_ofReal_atTop.comp h5).liminf_eq

/-- At the dual optimiser `h` for `y = u'(x)`, the wealth `I(y h)` costs at most `x` under every
element `k` of `D`: `E[I(y h) k] ≤ x`. The dual value may be infinite below `y`. -/
theorem integrable_inverseMarginal_mul
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y)
    (hk : k ∈ D) :
    Integrable (fun ω ↦ inverseMarginal U (y * h ω) * k ω) P ∧
      ∫ ω, inverseMarginal U (y * h ω) * k ω ∂P ≤ x := by
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hpos := hCD.dual_optimiser_pos hU hfin hx hy hh hopt
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht0 (n) : 0 < t n := Nat.one_div_pos_of_nat
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hz (n) : ∀ᵐ ω ∂P, 0 < y * h ω + t n * (y * k ω) := by
    filter_upwards [hpos, (hCD.right_subset hk).2] with ω h1 h2
    exact add_pos_of_pos_of_nonneg (mul_pos hy0 h1)
      (mul_nonneg (ht0 n).le (mul_nonneg hy0.le h2))
  have hnn (n) : 0 ≤ᵐ[P] fun ω ↦ inverseMarginal U (y * h ω + t n * (y * k ω)) * k ω := by
    filter_upwards [hz n, (hCD.right_subset hk).2] with ω h1 h2
    exact mul_nonneg (hU.inverseMarginal_pos h1).le h2
  have hle (n) := (lintegral_ofReal_le_iff ((hU.aemeasurable_inverseMarginal
    (((hCD.right_subset hh).1.const_mul y).add
      (((hCD.right_subset hk).1.const_mul y).const_mul (t n))) (hz n)).mul
    (hCD.right_subset hk).1) (hnn n) hx.le).1 (hCD.lintegral_outward_le hU hfin hx hy hh hopt hk
      (hpos.mono fun _ ↦ Or.inl) (ht0 n))
  refine integrable_and_integral_le_of_tendsto (fun n ↦ (hle n).1)
    (integrable_zero _ _ _) hnn
    (.of_forall fun n ↦ (hle n).2) tendsto_const_nhds ?_
  filter_upwards [hpos] with ω h1
  have h2 : Tendsto (fun n ↦ y * h ω + t n * (y * k ω)) atTop (𝓝 (y * h ω)) := by
    simpa using (ht.mul_const (y * k ω)).const_add (y * h ω)
  exact (((hU.continuousOn_inverseMarginal.continuousAt
    (Ioi_mem_nhds (mul_pos hy0 h1))).tendsto.comp h2)).mul_const _

/-- At the dual optimiser `h` for `y = u'(x)`, the wealth `I(y h)` belongs to `x C`. The dual value
may be infinite below `y`. -/
theorem inverseMarginal_div_mem (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y) :
    (fun ω ↦ inverseMarginal U (y * h ω) / x) ∈ C := by
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hpos : ∀ᵐ ω ∂P, 0 < y * h ω := by
    filter_upwards [hCD.dual_optimiser_pos hU hfin hx hy hh hopt] with ω hω using mul_pos hy0 hω
  exact hCD.div_mem_left hx ⟨hU.aemeasurable_inverseMarginal
    ((hCD.right_subset hh).1.const_mul y) hpos,
    hpos.mono fun ω hω ↦ (hU.inverseMarginal_pos hω).le⟩
    fun k hk ↦ hCD.integrable_inverseMarginal_mul hU hfin hx hy hh hopt hk

/-- One of the two values is finite somewhere exactly if the other one is. -/
theorem exists_primalUtilityValue_lt_top_iff :
    (∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) ↔
      ∃ y, 0 < y ∧ dualUtilityValue P U D y < ⊤ := by
  refine ⟨fun hfin ↦ ?_, fun ⟨y, hy, hv⟩ ↦ ⟨1, one_pos, ?_⟩⟩
  · obtain ⟨y, hy, h⟩ := hCD.exists_forall_dualUtilityValue_lt_top hU hfin
    exact ⟨y, hy, h y le_rfl⟩
  · refine (hCD.primalUtilityValue_le_add one_pos hy).trans_lt ?_
    rw [← hCD.coe_toReal_dualUtilityValue hy hv, ← EReal.coe_add]
    exact EReal.coe_lt_top _

/-- Moving inward from the dual optimiser `h` at `y = u'(x)`, towards `z k` for the dual optimiser
`k` at a level `z` with a finite dual value. -/
private theorem sub_mul_le_inward (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤)
    (hx : 0 < x) (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y)
    {z : ℝ} (hz : 0 < z) (hv : dualUtilityValue P U D z < ⊤) :
    (y - z) * x ≤ y * ∫ ω, inverseMarginal U (y * h ω) * h ω ∂P := by
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hvy := hCD.dualUtilityValue_deriv hU hfin hx hy
  have hpos := hCD.dual_optimiser_pos hU hfin hx hy hh hopt
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hCD.exists_integrable_dual hh (hopt ▸ hvy ▸ EReal.coe_ne_top _)
  rw [hopt, hvy, EReal.coe_eq_coe_iff] at hφ2
  obtain ⟨k, hk, χ, hχ, hχ1, hχ2, -⟩ := hCD.exists_dual_attained hU hz hv
  have hXnn {f : Ω → ℝ} (hf : f ∈ D) : 0 ≤ᵐ[P] fun ω ↦ inverseMarginal U (y * h ω) * f ω := by
    filter_upwards [hpos, (hCD.right_subset hf).2] with ω h1 h2
    exact mul_nonneg (hU.inverseMarginal_pos (mul_pos hy0 h1)).le h2
  have hXi {f : Ω → ℝ} (hf : f ∈ D) :=
    (hCD.integrable_inverseMarginal_mul hU hfin hx hy hh hopt hf).1
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1 + 1)
  have ht0 (n) : 0 < t n := by positivity
  have ht1 (n) : t n < 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [div_lt_one (by positivity)]
    linarith
  have ht : Tendsto t atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    simpa [t, Function.comp_def] using this
  have hw0 (n) : 0 < (1 - t n) * y + t n * z :=
    add_pos (mul_pos (sub_pos.2 (ht1 n)) hy0) (mul_pos (ht0 n) hz)
  let m : ℕ → Ω → ℝ := fun n ω ↦
    ((1 - t n) * y * h ω + t n * z * k ω) / ((1 - t n) * y + t n * z)
  have hmD (n) : m n ∈ D := hCD.isConvexSolidClosed_right.convex.add_div_mem hh hk
    (mul_pos (sub_pos.2 (ht1 n)) hy0).le (mul_pos (ht0 n) hz).le (hw0 n)
  have hwm (n ω) : ((1 - t n) * y + t n * z) * m n ω =
      (1 - t n) * (y * h ω) + t n * (z * k ω) := by
    simp only [m]
    rw [mul_div_cancel₀ _ (hw0 n).ne']
    ring
  have hVle (n) : ∀ᵐ ω ∂P, utilityConjugate U (((1 - t n) * y + t n * z) * m n ω) ≤
      (((1 - t n) * φ ω + t n * χ ω : ℝ) : EReal) := by
    filter_upwards [hφ1, hχ1] with ω h1 h2
    rw [hwm]
    exact utilityConjugate_add_le (sub_pos.2 (ht1 n)).le (ht0 n).le (by ring) h1.le h2.le
  have hci (n) : Integrable (fun ω ↦ (1 - t n) * φ ω + t n * χ ω) P :=
    (hφ.const_mul _).add (hχ.const_mul _)
  have hrep (n) := hCD.exists_integrable_dual (y := (1 - t n) * y + t n * z) (U := U) (hmD n)
    (ne_top_of_le_ne_top (EReal.coe_ne_top _)
      ((erealIntegral_mono (hVle n)).trans_eq (erealIntegral_coe (hci n))))
  choose ψ hψ hψ1 hψ2 using hrep
  have hlow (n) : t n * ((y - z) * x) ≤ ∫ ω, ψ n ω ∂P - ∫ ω, φ ω ∂P := by
    have h1 := (hCD.primalUtilityValue_le_add (U := U) hx (hw0 n)).trans
      (add_le_add_left (dualUtilityValue_le (hmD n) _) _)
    rw [hψ2, ← hCD.coe_toReal_primalUtilityValue hU hfin hx, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
    rw [← hφ2]
    linarith
  -- the slopes of the conjugate are below the chord
  let q : ℕ → Ω → ℝ := fun n ω ↦ χ ω - φ ω - (t n)⁻¹ * (ψ n ω - φ ω)
  have hq0 (n) : 0 ≤ᵐ[P] q n := by
    filter_upwards [hVle n, hψ1 n] with ω h1 h2
    rw [h2, EReal.coe_le_coe_iff] at h1
    have h3 : (t n)⁻¹ * (ψ n ω - φ ω) ≤ (t n)⁻¹ * (t n * (χ ω - φ ω)) :=
      mul_le_mul_of_nonneg_left (by linarith) (inv_pos.2 (ht0 n)).le
    rw [inv_mul_cancel_left₀ (ht0 n).ne'] at h3
    exact sub_nonneg.2 h3
  have hqi (n) : Integrable (q n) P := (hχ.sub hφ).sub (((hψ n).sub hφ).const_mul _)
  have hqb (n) : ∫ ω, q n ω ∂P ≤ ∫ ω, χ ω ∂P - ∫ ω, φ ω ∂P - (y - z) * x := by
    have h1 : ∫ ω, q n ω ∂P = ∫ ω, χ ω ∂P - ∫ ω, φ ω ∂P -
        (t n)⁻¹ * (∫ ω, ψ n ω ∂P - ∫ ω, φ ω ∂P) := by
      simp only [q]
      rw [integral_sub (f := fun ω ↦ χ ω - φ ω) (g := fun ω ↦ (t n)⁻¹ * (ψ n ω - φ ω))
        (hχ.sub hφ) (((hψ n).sub hφ).const_mul _), integral_sub hχ hφ,
        integral_const_mul, integral_sub (hψ n) hφ]
    have h2 := mul_le_mul_of_nonneg_left (hlow n) (inv_pos.2 (ht0 n)).le
    rw [inv_mul_cancel_left₀ (ht0 n).ne'] at h2
    rw [h1]
    linarith
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ q n ω) atTop (𝓝 (χ ω - φ ω -
      (y * (inverseMarginal U (y * h ω) * h ω) - z * (inverseMarginal U (y * h ω) * k ω)))) := by
    filter_upwards [hφ1, hpos, ae_all_iff.2 hψ1] with ω h1 h2 h3
    have hd : HasDerivAt (fun s ↦ (utilityConjugate U (y * h ω + s * (z * k ω - y * h ω))).toReal)
        (-inverseMarginal U (y * h ω) * (z * k ω - y * h ω)) 0 := by
      have h4 : HasDerivAt (fun s : ℝ ↦ y * h ω + s * (z * k ω - y * h ω))
          (z * k ω - y * h ω) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (z * k ω - y * h ω)).const_add (y * h ω)
      exact (hU.hasDerivAt_utilityConjugate (mul_pos hy0 h2)).comp_of_eq (x := 0) h4 (by simp)
    have h5 := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp
      (tendsto_nhdsWithin_iff.2 ⟨ht, .of_forall fun n ↦ (ht0 n).ne'⟩)
    have h6 : -inverseMarginal U (y * h ω) * (z * k ω - y * h ω) =
        y * (inverseMarginal U (y * h ω) * h ω) - z * (inverseMarginal U (y * h ω) * k ω) := by
      ring
    rw [h6] at h5
    refine (h5.const_sub (χ ω - φ ω)).congr fun n ↦ ?_
    have h7 : y * h ω + (0 + t n) * (z * k ω - y * h ω) =
        ((1 - t n) * y + t n * z) * m n ω := by
      rw [hwm]
      ring
    simp only [Function.comp_apply, smul_eq_mul, q]
    rw [h7, h3 n, EReal.toReal_coe, zero_mul, add_zero, h1, EReal.toReal_coe]
  have h2 := (integrable_and_integral_le_of_tendsto hqi (integrable_zero _ _ _) hq0
    (.of_forall hqb)
    tendsto_const_nhds hlim).2
  rw [integral_sub (f := fun ω ↦ χ ω - φ ω)
    (g := fun ω ↦ y * (inverseMarginal U (y * h ω) * h ω) -
      z * (inverseMarginal U (y * h ω) * k ω))
    (hχ.sub hφ) (((hXi hh).const_mul y).sub ((hXi hk).const_mul z)), integral_sub hχ hφ,
    integral_sub ((hXi hh).const_mul y) ((hXi hk).const_mul z),
    integral_const_mul, integral_const_mul] at h2
  have h3 := mul_nonneg hz.le (integral_nonneg_of_ae (hXnn hk))
  linarith

/-- **The budget equation.** If the dual value is finite everywhere, the wealth `X = I(y h)` built
from the dual optimiser `h` at `y = u'(x)` satisfies `E[X y h] = x y`. -/
theorem integral_inverseMarginal_mul (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y) :
    Integrable (fun ω ↦ inverseMarginal U (y * h ω) * (y * h ω)) P ∧
      ∫ ω, inverseMarginal U (y * h ω) * (y * h ω) ∂P = x * y := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hpos := hCD.dual_optimiser_pos hU hfin hx hy hh hopt
  obtain ⟨hi, hup⟩ := hCD.integrable_inverseMarginal_mul hU hfin hx hy hh hopt hh
  have hdown : y * x ≤ y * ∫ ω, inverseMarginal U (y * h ω) * h ω ∂P := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := hCD.sub_mul_le_inward hU hfin hx hy hh hopt (div_pos hε hx)
      (hv _ (div_pos hε hx))
    rw [sub_mul, div_mul_cancel₀ _ hx.ne'] at h1
    linarith
  have heq := hup.antisymm (le_of_mul_le_mul_left hdown hy0)
  have hform (ω) : inverseMarginal U (y * h ω) * (y * h ω) =
      y * (inverseMarginal U (y * h ω) * h ω) := by ring
  simp_rw [hform]
  exact ⟨hi.const_mul y, by rw [integral_const_mul, heq, mul_comm]⟩

/-- **The optimisers** if the dual value is finite everywhere. For `x > 0` let `y = u'(x)` and let
`h` be the dual optimiser at `y`. Then `h` is positive, `X = I(y h)` belongs to `x C`,
`E[U(X)] = u(x)`, `E[X y h] = x y`, and `X / x` is the only primal optimiser. -/
theorem exists_optimisers (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) :
    ∃ h ∈ D, (∀ᵐ ω ∂P, 0 < h ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y ∧
      ∃ g ∈ C, (∀ᵐ ω ∂P, x * g ω = inverseMarginal U (y * h ω)) ∧
        erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) = primalUtilityValue P U C x ∧
        Integrable (fun ω ↦ x * g ω * (y * h ω)) P ∧ ∫ ω, x * g ω * (y * h ω) ∂P = x * y ∧
        ∀ g' ∈ C, erealIntegral P (fun ω ↦ extendedUtility U (x * g' ω)) =
          primalUtilityValue P U C x → g' =ᵐ[P] g := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hy0 : 0 < y := hy ▸ hCD.deriv_primalUtilityValue_pos hU hfin hx
  have hvy := hCD.dualUtilityValue_deriv hU hfin hx hy
  obtain ⟨h, hh, hopt, -⟩ := hCD.exists_dual_optimiser hU hy0 (hv y hy0)
  have hpos := hCD.dual_optimiser_pos hU hfin hx hy hh hopt
  obtain ⟨φ, hφ, hφ1, hφ2⟩ := hCD.exists_integrable_dual hh (hopt ▸ hvy ▸ EReal.coe_ne_top _)
  rw [hopt, hvy, EReal.coe_eq_coe_iff] at hφ2
  obtain ⟨hXi, hXv⟩ := hCD.integral_inverseMarginal_mul hU hv hx hy hh hopt
  have hxg (ω) : x * (inverseMarginal U (y * h ω) / x) = inverseMarginal U (y * h ω) :=
    mul_div_cancel₀ _ hx.ne'
  refine ⟨h, hh, hpos, hopt, fun ω ↦ inverseMarginal U (y * h ω) / x,
    hCD.inverseMarginal_div_mem hU hfin hx hy hh hopt, ae_of_all _ hxg, ?_, ?_, ?_, ?_⟩
  · have h1 : ∀ᵐ ω ∂P, extendedUtility U (x * (inverseMarginal U (y * h ω) / x)) =
        ((φ ω + inverseMarginal U (y * h ω) * (y * h ω) : ℝ) : EReal) := by
      filter_upwards [hpos, hφ1] with ω h2 h3
      have h4 := mul_pos hy0 h2
      rw [hU.utilityConjugate_eq h4, EReal.coe_eq_coe_iff] at h3
      rw [hxg, extendedUtility_of_pos U (hU.inverseMarginal_pos h4), ← h3, sub_add_cancel]
    rw [erealIntegral_congr h1, erealIntegral_coe
      (f := fun ω ↦ φ ω + inverseMarginal U (y * h ω) * (y * h ω)) (hφ.add hXi),
      integral_add hφ hXi, hXv, ← hφ2, sub_add_cancel,
      hCD.coe_toReal_primalUtilityValue hU hfin hx]
  · simpa only [hxg] using hXi
  · simpa only [hxg] using hXv
  · intro g hg hgopt
    have hux := hCD.coe_toReal_primalUtilityValue hU hfin hx
    obtain ⟨ψ, hψ, hψ1, hψ2⟩ := hCD.exists_integrable_primal hU hg
      (hgopt ▸ (hCD.bot_lt_primalUtilityValue hx).ne')
      (hgopt ▸ (hCD.primalUtilityValue_lt_top hU hfin hx).ne)
    rw [hgopt, ← hux, EReal.coe_eq_coe_iff] at hψ2
    have hgi := (hCD.integrable_mul hg hh).const_mul (x * y)
    have hle : ψ ≤ᵐ[P] fun ω ↦ φ ω + x * y * (g ω * h ω) := by
      filter_upwards [hφ1, hψ1, (hCD.left_subset hg).2] with ω h1 h2 h3
      have h4 := extendedUtility_le_add (U := U) (mul_nonneg hx.le h3) (y * h ω)
      rw [h1, h2, ← EReal.coe_add, EReal.coe_le_coe_iff] at h4
      linarith
    have heq : ∫ ω, ψ ω ∂P = ∫ ω, (φ ω + x * y * (g ω * h ω)) ∂P := by
      refine le_antisymm (integral_mono_ae hψ (hφ.add hgi) hle) ?_
      rw [integral_add hφ hgi, integral_const_mul, ← hψ2, ← hφ2]
      have := mul_le_mul_of_nonneg_left (hCD.integral_mul_le_one hg hh) (mul_pos hx hy0).le
      linarith
    filter_upwards [(integral_eq_iff_of_ae_le hψ (hφ.add hgi) hle).1 heq, hφ1, hψ1, hpos,
      (hCD.left_subset hg).2] with ω h1 h2 h3 h4 h5
    have h6 := hU.eq_inverseMarginal_of_le (mul_nonneg hx.le h5) (mul_pos hy0 h4) (by
      rw [h2, h3, h1, ← EReal.coe_add]
      refine EReal.coe_le_coe_iff.2 (le_of_eq ?_)
      simp only [Pi.add_apply]
      ring)
    rw [← h6, mul_div_cancel_left₀ _ hx.ne']

/-- **The primal value is again an Inada utility** if the dual value is finite everywhere. -/
theorem isInadaUtility_primalUtilityValue (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) :
    IsInadaUtility fun x ↦ (primalUtilityValue P U C x).toReal := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hc := hCD.concaveOn_primalUtilityValue hU hfin
  have hd := fun x (hx : 0 < x) ↦ hCD.differentiableAt_primal hU hfin hx
  have hanti := hc.antitoneOn_deriv hd
  have hinj : InjOn (deriv fun x ↦ (primalUtilityValue P U C x).toReal) (Ioi 0) := by
    intro a ha b hb hab
    have hy0 := hCD.deriv_primalUtilityValue_pos hU hfin ha
    obtain ⟨h, hh, hopt, -⟩ := hCD.exists_dual_optimiser hU hy0 (hv _ hy0)
    have h1 := (hCD.integral_inverseMarginal_mul hU hv ha rfl hh hopt).2
    have h2 := (hCD.integral_inverseMarginal_mul hU hv hb hab hh hopt).2
    exact mul_right_cancel₀ hy0.ne' (h1.symm.trans h2)
  refine ⟨?_, hd, hCD.tendsto_deriv_primalUtilityValue_zero hU hfin, ?_⟩
  · refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi 0)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    exact fun a ha b hb hab ↦ lt_of_le_of_ne (hanti ha hb hab.le)
      fun h ↦ hab.ne (hinj ha hb h.symm)
  · refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · filter_upwards [eventually_gt_atTop 0] with x hx
      exact ha.trans (hCD.deriv_primalUtilityValue_pos hU hfin hx)
    · have hex : ∃ x, 0 < x ∧ deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x < a := by
        by_contra! hle
        -- a marginal value of at least `a` makes the dual value infinite below `a`
        have ha2 := half_pos ha
        have hva := hCD.coe_toReal_dualUtilityValue ha2 (hv _ ha2)
        set w := (dualUtilityValue P U D (a / 2)).toReal
        set b := (primalUtilityValue P U C 1).toReal with hb
        set z := 1 + 2 * (|w| + |b| + a) / a with hz
        have hz1 : 1 ≤ z := by
          rw [hz]
          have : 0 ≤ 2 * (|w| + |b| + a) / a := by positivity
          linarith
        have hz0 : 0 < z := one_pos.trans_le hz1
        have h1 := hc.le_add_deriv_mul_sub hz0 one_pos (hd z hz0)
        have h2 := mul_le_mul_of_nonneg_right (hle z hz0) (sub_nonneg.2 hz1)
        have h3 := hCD.primalUtilityValue_le_add (U := U) hz0 ha2
        rw [← hva, ← hCD.coe_toReal_primalUtilityValue hU hfin hz0, ← EReal.coe_add,
          EReal.coe_le_coe_iff] at h3
        have h4 : a * (z - 1) = 2 * (|w| + |b| + a) := by
          rw [hz]
          field_simp
          ring
        rw [← hb] at h1
        linarith [le_abs_self w, neg_abs_le b]
      obtain ⟨x, hx, hxa⟩ := hex
      filter_upwards [eventually_ge_atTop x] with z hz
      exact (hanti hx (hx.trans_le hz) hz).trans_lt hxa

/-- The dual value is the conjugate of the primal value as a real function. So if the dual value is
finite everywhere, it has all properties of the conjugate of an Inada utility. -/
theorem dualUtilityValue_eq_utilityConjugate
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hy : 0 < y) :
    dualUtilityValue P U D y =
      utilityConjugate (fun x ↦ (primalUtilityValue P U C x).toReal) y := by
  rw [hCD.dualUtilityValue_eq_iSup hU hy]
  refine iSup_congr fun x ↦ iSup_congr fun hx ↦ ?_
  rw [EReal.coe_sub, hCD.coe_toReal_primalUtilityValue hU hfin hx]

/-- **The primal value is an Inada utility exactly if the dual value is finite everywhere.** -/
theorem isInadaUtility_primalUtilityValue_iff :
    IsInadaUtility (fun x ↦ (primalUtilityValue P U C x).toReal) ↔
      ∀ y, 0 < y → dualUtilityValue P U D y < ⊤ := by
  refine ⟨fun h y hy ↦ ?_, hCD.isInadaUtility_primalUtilityValue hU⟩
  have hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤ := by
    by_contra! hinf
    have h1 := h.strictMonoOn (mem_Ioi.2 one_pos) (mem_Ioi.2 two_pos) one_lt_two
    rw [top_le_iff.1 (hinf 1 one_pos), top_le_iff.1 (hinf 2 two_pos)] at h1
    exact lt_irrefl _ h1
  rw [hCD.dualUtilityValue_eq_utilityConjugate hU hfin hy]
  exact (h.utilityConjugate_ne_top hy).lt_top

/-- The dual value is continuously differentiable if it is finite everywhere. -/
theorem contDiffOn_dualUtilityValue (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) :
    ContDiffOn ℝ 1 (fun y ↦ (dualUtilityValue P U D y).toReal) (Ioi 0) := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  refine (hCD.isInadaUtility_primalUtilityValue hU hv).contDiffOn_utilityConjugate.congr
    fun y hy ↦ ?_
  rw [hCD.dualUtilityValue_eq_utilityConjugate hU hfin hy]

/-- The slope of the dual value at `y`: `-v'(y) = E[I(y h) h]` for the dual optimiser `h` at `y`, if
the dual value is finite everywhere. -/
theorem hasDerivAt_dualUtilityValue (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) (hy : 0 < y)
    (hh : h ∈ D)
    (hopt : erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y) :
    HasDerivAt (fun y ↦ (dualUtilityValue P U D y).toReal)
      (-∫ ω, inverseMarginal U (y * h ω) * h ω ∂P) y := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  have hI := hCD.isInadaUtility_primalUtilityValue hU hv
  have h1 := (hCD.integral_inverseMarginal_mul hU hv (hI.inverseMarginal_pos hy)
    (hI.deriv_inverseMarginal hy).symm hh hopt).2
  have h2 (ω) : inverseMarginal U (y * h ω) * (y * h ω) =
      y * (inverseMarginal U (y * h ω) * h ω) := by ring
  simp_rw [h2] at h1
  rw [integral_const_mul, mul_comm _ y] at h1
  rw [mul_left_cancel₀ hy.ne' h1]
  refine (hI.hasDerivAt_utilityConjugate hy).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hy] with z hz
  rw [hCD.dualUtilityValue_eq_utilityConjugate hU hfin hz]

private theorem deriv_dualUtilityValue_eq (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤)
    (hy : 0 < y) : deriv (fun y ↦ (dualUtilityValue P U D y).toReal) y =
      -inverseMarginal (fun x ↦ (primalUtilityValue P U C x).toReal) y := by
  have hfin := (hCD.exists_primalUtilityValue_lt_top_iff hU).2 ⟨1, one_pos, hv 1 one_pos⟩
  refine (((hCD.isInadaUtility_primalUtilityValue hU hv).hasDerivAt_utilityConjugate
    hy).congr_of_eventuallyEq ?_).deriv
  filter_upwards [Ioi_mem_nhds hy] with z hz
  rw [hCD.dualUtilityValue_eq_utilityConjugate hU hfin hz]

/-- `v'(0+) = -∞` if the dual value is finite everywhere. -/
theorem tendsto_deriv_dualUtilityValue_zero
    (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) :
    Tendsto (deriv fun y ↦ (dualUtilityValue P U D y).toReal) (𝓝[>] 0) atBot := by
  refine (tendsto_neg_atTop_atBot.comp
    (hCD.isInadaUtility_primalUtilityValue hU hv).tendsto_inverseMarginal_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (hCD.deriv_dualUtilityValue_eq hU hv hy).symm

/-- `v'(∞) = 0` if the dual value is finite everywhere. -/
theorem tendsto_deriv_dualUtilityValue_atTop
    (hv : ∀ y, 0 < y → dualUtilityValue P U D y < ⊤) :
    Tendsto (deriv fun y ↦ (dualUtilityValue P U D y).toReal) atTop (𝓝 0) := by
  have h1 := ((hCD.isInadaUtility_primalUtilityValue hU hv).tendsto_inverseMarginal_atTop.mono_right
    nhdsWithin_le_nhds).neg
  rw [neg_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with y hy
  exact (hCD.deriv_dualUtilityValue_eq hU hv hy).symm

/-- **Asymptotic elasticity below one makes the dual value finite everywhere.** -/
theorem dualUtilityValue_lt_top (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hy : 0 < y) :
    dualUtilityValue P U D y < ⊤ := by
  obtain ⟨μ, hμ, A, hA⟩ := hU.exists_utilityConjugate_mul_le hAE
  have hstep (z : ℝ) (hz : 0 < z) (hv : dualUtilityValue P U D z < ⊤) :
      dualUtilityValue P U D (μ * z) < ⊤ := by
    obtain ⟨h, hh, φ, hφ, hφ1, -⟩ := hCD.exists_dual_attained hU hz hv
    have hi : Integrable (fun ω ↦ max A 0 + 2 * |φ ω|) P :=
      (integrable_const _).add (hφ.abs.const_mul 2)
    refine (dualUtilityValue_le hh _).trans_lt (lt_of_le_of_lt (erealIntegral_mono ?_)
      ((erealIntegral_coe hi).trans_lt (EReal.coe_lt_top _)))
    filter_upwards [hφ1, (hCD.right_subset hh).2] with ω h1 h2
    have h2 : 0 ≤ h ω := h2
    rw [mul_assoc]
    rcases h2.eq_or_lt with h3 | h3
    · rw [← h3, mul_zero] at h1
      rw [← h3, mul_zero, mul_zero, h1, EReal.coe_le_coe_iff]
      linarith [le_max_right A 0, le_abs_self (φ ω), abs_nonneg (φ ω)]
    · have h4 := mul_pos hz h3
      have h5 := hA _ h4
      rw [h1, EReal.toReal_coe] at h5
      rw [← hU.coe_toReal_utilityConjugate (mul_pos hμ.1 h4), EReal.coe_le_coe_iff]
      linarith [le_max_left A 0]
  obtain ⟨y₀, hy₀, hv₀⟩ := hCD.exists_forall_dualUtilityValue_lt_top hU hfin
  have hpow (n : ℕ) : dualUtilityValue P U D (μ ^ n * y₀) < ⊤ := by
    induction n with
    | zero => simpa using hv₀ y₀ le_rfl
    | succ n ih =>
      rw [pow_succ', mul_assoc]
      exact hstep _ (mul_pos (pow_pos hμ.1 n) hy₀) ih
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hy hy₀) hμ.2
  exact (hCD.antitone_dualUtilityValue ((lt_div_iff₀ hy₀).1 hn).le).trans_lt (hpow n)

/-- **Utility duality under asymptotic elasticity below one.** Let the primal value `u` be finite
somewhere and `AE(U) < 1`. For `x > 0` let `y = u'(x)`. Then the dual problem at `y` has an
optimiser `h`, which is positive, `X = I(y h)` belongs to `x C`, `E[U(X)] = u(x)`,
`E[X y h] = x y`, and `X / x` is the only primal optimiser. -/
theorem exists_optimisers_of_asymptoticElasticity_lt_one (hAE : asymptoticElasticity U < 1)
    (hfin : ∃ x, 0 < x ∧ primalUtilityValue P U C x < ⊤) (hx : 0 < x)
    (hy : y = deriv (fun x ↦ (primalUtilityValue P U C x).toReal) x) :
    ∃ h ∈ D, (∀ᵐ ω ∂P, 0 < h ω) ∧
      erealIntegral P (fun ω ↦ utilityConjugate U (y * h ω)) = dualUtilityValue P U D y ∧
      ∃ g ∈ C, (∀ᵐ ω ∂P, x * g ω = inverseMarginal U (y * h ω)) ∧
        erealIntegral P (fun ω ↦ extendedUtility U (x * g ω)) = primalUtilityValue P U C x ∧
        Integrable (fun ω ↦ x * g ω * (y * h ω)) P ∧ ∫ ω, x * g ω * (y * h ω) ∂P = x * y ∧
        ∀ g' ∈ C, erealIntegral P (fun ω ↦ extendedUtility U (x * g' ω)) =
          primalUtilityValue P U C x → g' =ᵐ[P] g :=
  hCD.exists_optimisers hU (fun _ hz ↦ hCD.dualUtilityValue_lt_top hU hAE hfin hz) hx hy

end IsUtilityDualPair

end MathFinLib
