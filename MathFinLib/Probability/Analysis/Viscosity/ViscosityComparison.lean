/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.Viscosity.ViscositySolution
public import Mathlib.Algebra.Order.Group.CompleteLattice
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Comparison of viscosity solutions

Let `F (x, r, p, X)` increase strictly in `r`. The comparison principle says that a viscosity
subsolution `u` of `F (x, u, Du, D²u) = 0` lies below a viscosity supersolution `v` if it does so on
the boundary. For smooth functions one looks at a maximum of `u - v`, where the first derivatives
agree and the second derivatives are ordered. Without smoothness one takes maxima `(x, y)` of
`u x - v y - α / 2 * ‖x - y‖ ^ 2` for `α → ∞` (`exists_seq_isMaxOn_sub_penalty`), and Ishii's lemma
supplies elements of the closed jets of `u` at `x` and of `v` at `y` with ordered operators. The two
points are different, so `F` has to satisfy a condition on its dependence on `x`, the
`StructureCondition`. On an unbounded set a multiple of a function that tends to infinity is
subtracted from `u`, so that the maxima exist.

The main example is the Hamilton–Jacobi–Bellman equation
`c u - sup_a (b_a · Du + tr (σ_a σ_aᵀ D²u) / 2 + f_a) = 0` of stochastic control, with an arbitrary
set of controls. The drifts and volatilities are Lipschitz uniformly in the control and bounded in
the control at `0`, so they may grow linearly, and the volatilities may be degenerate or zero; the
running rewards `f_a` are uniformly equicontinuous and bounded above. Then the equation need not
have a bounded `C²` solution, but it has at most one bounded viscosity solution. That the value
function of a control problem is this solution is not proved here.

## Main definitions

* `StructureCondition`: condition (3.14) of the User's Guide.
* `diffusionOperator`, `hjbOperator`: the operators of a diffusion and of a family of controlled
  diffusions.

## Main results

* `IsViscositySubsolution.le_of_structure_condition`: the comparison principle on an open set, with
  a penalty at infinity.
* `IsViscositySubsolution.le_of_isBounded`: the principle on a bounded open set.
* `IsViscositySubsolution.le_of_forall_exists_sub_le`: the principle on any open set for an operator
  that is uniformly continuous in the derivatives, with coefficients of linear growth.
* `diffusionOperator_gradient`: the operator of a diffusion at the derivatives of a `C²` function.
* `continuous_hjbOperator`, `antitone_hjbOperator`, `structureCondition_hjbOperator`: the
  Hamilton–Jacobi–Bellman operator is continuous and degenerate elliptic and satisfies the structure
  condition.
* `IsViscositySubsolution.le_of_hjbOperator`, `IsViscositySubsolution.le_of_hjbOperator_univ`,
  `IsViscositySubsolution.le_of_discounted_hjb`: comparison for the Hamilton–Jacobi–Bellman
  equation, on an open set, on the whole space, and for a constant discount rate.
* `IsViscositySolution.eqOn_of_hjbOperator`, `IsViscositySolution.eq_of_hjbOperator`: uniqueness.

## References

* [M. G. Crandall, H. Ishii and P.-L. Lions, *User's guide to viscosity solutions of second order
  partial differential equations*][CrandallIshiiLions1992], sections 3 and 5
* [H. Pham, *Continuous-time Stochastic Control and Optimization with Financial
  Applications*][Pham2009], Chapter 4

## Tags

viscosity solution, comparison principle, Hamilton–Jacobi–Bellman equation, degenerate elliptic
equation, stochastic control, uniqueness, MSC 49L25, MSC 35D40, MSC 49L20
-/

@[expose] public section

namespace MathFinLib

open Filter Set Metric Bornology
open scoped Topology RealInnerProductSpace Gradient NNReal InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u v : E → ℝ}

/-! ### The general comparison principle -/

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
/-- **Doubling of variables.** Let `U` be upper and `v` lower semicontinuous on the nonempty closed
set `C`, let the sets `{x ∈ C | a ≤ U x}` be bounded and `v` bounded below on `C`. Then there are
penalties `α n → ∞` and maxima `(x n, y n)` of `U x - v y - α n / 2 * ‖x - y‖ ^ 2` on `C × C` such
that `x n` and `y n` converge to a maximum `z` of `U - v` on `C`, and `α n * ‖x n - y n‖ ^ 2 → 0`.
-/
theorem exists_seq_isMaxOn_sub_penalty [ProperSpace E] {C : Set E} (hC : IsClosed C)
    (hne : C.Nonempty) {U v : E → ℝ} (hU : UpperSemicontinuousOn U C)
    (hv : LowerSemicontinuousOn v C) (hUb : ∀ a, IsBounded {x ∈ C | a ≤ U x})
    (hvb : BddBelow (v '' C)) :
    ∃ (α : ℕ → ℝ) (x y : ℕ → E), ∃ z ∈ C, (∀ n, 0 < α n ∧ x n ∈ C ∧ y n ∈ C ∧
        IsMaxOn (fun w : E × E ↦ U w.1 - v w.2 - α n / 2 * ‖w.1 - w.2‖ ^ 2) (C ×ˢ C)
          (x n, y n)) ∧
      Tendsto α atTop atTop ∧ Tendsto x atTop (𝓝 z) ∧ Tendsto y atTop (𝓝 z) ∧
      Tendsto (fun n ↦ α n * ‖x n - y n‖ ^ 2) atTop (𝓝 0) ∧
      IsMaxOn (fun w ↦ U w - v w) C z := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨m, hm⟩ := hvb
  have hm (y : E) (hy : y ∈ C) : m ≤ v y := hm (mem_image_of_mem v hy)
  let Φ : ℝ → E × E → ℝ := fun α w ↦ U w.1 - v w.2 - α / 2 * ‖w.1 - w.2‖ ^ 2
  have hΦ₀ (α : ℝ) : Φ α (x₀, x₀) = U x₀ - v x₀ := by simp [Φ]
  -- `U` is bounded above on `C`
  obtain ⟨r, hr⟩ := (hUb (U x₀ - v x₀ + m)).subset_closedBall 0
  have hxr {α : ℝ} (hα : 0 < α) {w : E × E} (hw : w ∈ C ×ˢ C) (h : U x₀ - v x₀ ≤ Φ α w) :
      w.1 ∈ closedBall 0 r := by
    have h1 : 0 ≤ α / 2 * ‖w.1 - w.2‖ ^ 2 := by positivity
    have h2 : U x₀ - v x₀ ≤ U w.1 - v w.2 - α / 2 * ‖w.1 - w.2‖ ^ 2 := h
    exact hr ⟨hw.1, by linarith [hm w.2 hw.2]⟩
  have hx₀r : x₀ ∈ closedBall 0 r := hxr one_pos ⟨hx₀, hx₀⟩ (hΦ₀ 1).ge
  obtain ⟨M, hM⟩ : ∃ M, ∀ x ∈ C ∩ closedBall 0 r, U x ≤ M := by
    obtain ⟨M, hM⟩ := (hU.mono inter_subset_left).bddAbove_of_isCompact
      ((isCompact_closedBall 0 r).inter_left hC)
    exact ⟨M, fun x hx ↦ hM (mem_image_of_mem U hx)⟩
  -- the maxima
  have hexists (α : ℝ) (hα : 0 < α) : ∃ w ∈ C ×ˢ C, IsMaxOn (Φ α) (C ×ˢ C) w := by
    have husc : UpperSemicontinuousOn (Φ α) (C ×ˢ C) := by
      have h1 : UpperSemicontinuousOn (fun w : E × E ↦ U w.1) (C ×ˢ C) :=
        hU.comp continuousOn_fst fun w hw ↦ hw.1
      have h2 : UpperSemicontinuousOn (fun w : E × E ↦ -v w.2) (C ×ˢ C) :=
        hv.neg.comp continuousOn_snd fun w hw ↦ hw.2
      have h3 : Continuous fun w : E × E ↦ -(α / 2 * ‖w.1 - w.2‖ ^ 2) := by fun_prop
      simp only [Φ, sub_eq_add_neg]
      exact (h1.add h2).add (by simpa [sub_eq_add_neg] using h3.continuousOn.upperSemicontinuousOn)
    set s := 2 * (M - m - (U x₀ - v x₀)) / α + 1 with hs
    let K : Set (E × E) := (C ×ˢ C) ∩ (closedBall 0 r ×ˢ closedBall 0 (r + s))
    have hKc : IsCompact K :=
      ((isCompact_closedBall 0 r).prod (isCompact_closedBall 0 (r + s))).inter_left (hC.prod hC)
    have hsub {w : E × E} (hw : w ∈ C ×ˢ C) (h : U x₀ - v x₀ ≤ Φ α w) : w ∈ K := by
      have h1 := hxr hα hw h
      refine ⟨hw, h1, ?_⟩
      have h2 : U x₀ - v x₀ ≤ U w.1 - v w.2 - α / 2 * ‖w.1 - w.2‖ ^ 2 := h
      have h3 : ‖w.1 - w.2‖ ^ 2 ≤ 2 * (M - m - (U x₀ - v x₀)) / α := by
        rw [le_div_iff₀ hα]
        linarith [hM w.1 ⟨hw.1, h1⟩, hm w.2 hw.2]
      have h4 : ‖w.1 - w.2‖ ≤ s := by nlinarith [sq_nonneg (‖w.1 - w.2‖ - 1)]
      rw [mem_closedBall_zero_iff] at h1 ⊢
      calc ‖w.2‖ = ‖w.1 - (w.1 - w.2)‖ := by rw [sub_sub_cancel]
        _ ≤ ‖w.1‖ + ‖w.1 - w.2‖ := norm_sub_le _ _
        _ ≤ r + s := add_le_add h1 h4
    have hx₀K := hsub (w := (x₀, x₀)) ⟨hx₀, hx₀⟩ (hΦ₀ α).ge
    obtain ⟨w, hwK, hw⟩ := (husc.mono inter_subset_left).exists_isMaxOn ⟨_, hx₀K⟩ hKc
    refine ⟨w, hwK.1, fun w' hw' ↦ ?_⟩
    by_cases h : U x₀ - v x₀ ≤ Φ α w'
    · exact hw (hsub hw' h)
    · exact (not_le.1 h).le.trans ((hΦ₀ α).ge.trans (hw hx₀K))
  have hpos (n : ℕ) : (0 : ℝ) < 2 ^ n := by positivity
  choose w hwC hw using fun n : ℕ ↦ hexists (2 ^ n) (hpos n)
  have hstep (n : ℕ) : 2 ^ n / 2 * ‖(w (n + 1)).1 - (w (n + 1)).2‖ ^ 2 ≤
      Φ (2 ^ n) (w n) - Φ (2 ^ (n + 1)) (w (n + 1)) := by
    have h1 : Φ (2 ^ n) (w (n + 1)) ≤ Φ (2 ^ n) (w n) := hw n (hwC (n + 1))
    simp only [Φ, pow_succ] at h1 ⊢
    linarith
  have hge (n : ℕ) : U x₀ - v x₀ ≤ Φ (2 ^ n) (w n) := (hΦ₀ _).ge.trans (hw n ⟨hx₀, hx₀⟩)
  have hlim : Tendsto (fun n ↦ Φ (2 ^ n) (w n)) atTop (𝓝 (⨅ n, Φ (2 ^ n) (w n))) := by
    refine tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n ↦ ?_)
      ⟨U x₀ - v x₀, forall_mem_range.2 hge⟩
    have : 0 ≤ (2 : ℝ) ^ n / 2 * ‖(w (n + 1)).1 - (w (n + 1)).2‖ ^ 2 := by positivity
    linarith [hstep n]
  have hpen : Tendsto (fun n ↦ (2 : ℝ) ^ (n + 1) * ‖(w (n + 1)).1 - (w (n + 1)).2‖ ^ 2) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ 4 * (Φ (2 ^ n) (w n) - Φ (2 ^ (n + 1)) (w (n + 1)))) atTop
        (𝓝 0) := by
      simpa using (hlim.sub (hlim.comp (tendsto_add_atTop_nat 1))).const_mul 4
    refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) h1
    calc _ = 4 * (2 ^ n / 2 * ‖(w (n + 1)).1 - (w (n + 1)).2‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hstep n) (by norm_num)
  -- a subsequence converges
  obtain ⟨z, hz, κ, hκ, hzlim⟩ := ((isCompact_closedBall 0 r).inter_left hC).tendsto_subseq
    fun n ↦ (⟨(hwC (n + 1)).1, hxr (hpos _) (hwC _) (hge _)⟩ :
      (w (n + 1)).1 ∈ C ∩ closedBall 0 r)
  have hpen' := hpen.comp hκ.tendsto_atTop
  have hdiff : Tendsto (fun n ↦ (w (κ n + 1)).1 - (w (κ n + 1)).2) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n ↦ ‖(w (κ n + 1)).1 - (w (κ n + 1)).2‖ ^ 2) atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) hpen'
      exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ one_le_two)
    simpa using h1.sqrt
  have hylim : Tendsto (fun n ↦ (w (κ n + 1)).2) atTop (𝓝 z) := by
    simpa using hzlim.sub hdiff
  refine ⟨fun n ↦ 2 ^ (κ n + 1), fun n ↦ (w (κ n + 1)).1, fun n ↦ (w (κ n + 1)).2, z, hz.1,
    fun n ↦ ⟨hpos _, (hwC _).1, (hwC _).2, hw _⟩, ?_, hzlim, hylim, hpen', fun y hy ↦ ?_⟩
  · exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      ((tendsto_add_atTop_nat 1).comp hκ.tendsto_atTop)
  · change U y - v y ≤ U z - v z
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h1 := (tendsto_nhdsWithin_iff.2 ⟨hzlim, Eventually.of_forall fun n ↦ (hwC _).1⟩).eventually
      (hU z hz.1 (U z + ε / 2) (by linarith))
    have h2 := (tendsto_nhdsWithin_iff.2 ⟨hylim, Eventually.of_forall fun n ↦ (hwC _).2⟩).eventually
      (hv z hz.1 (v z - ε / 2) (by linarith))
    obtain ⟨n, h1, h2⟩ := (h1.and h2).exists
    have h3 := hw (κ n + 1) (⟨hy, hy⟩ : (y, y) ∈ C ×ˢ C)
    have h4 : 0 ≤ (2 : ℝ) ^ (κ n + 1) / 2 * ‖(w (κ n + 1)).1 - (w (κ n + 1)).2‖ ^ 2 := by
      positivity
    simp only [Φ, mem_ofPred_eq, sub_self, norm_zero] at h3 ⊢
    simp only [Function.comp_apply] at h1
    linarith

section Principle

variable {F : E → ℝ → E → (E →L[ℝ] E) → ℝ} {Ω : Set E} {γ : ℝ}

/-- The **structure condition** on `F` in `Ω`: `F (y, r, α (x - y), Y) - F (x, r, α (x - y), X)` is
small if `α * ‖x - y‖ ^ 2 + ‖x - y‖` is small, uniformly in `α > 0`, `x, y ∈ Ω`, `|r| ≤ R` and in
the symmetric operators with `-3α (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ ⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3α ‖h - k‖ ^ 2` for
all `h` and `k`. This is condition (3.14) of the User's Guide, with a modulus of continuity that may
depend on `R`. -/
def StructureCondition (F : E → ℝ → E → (E →L[ℝ] E) → ℝ) (Ω : Set E) : Prop :=
  ∀ R, ∀ ε > 0, ∃ δ > 0, ∀ α > 0, ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ r, ∀ X Y : E →L[ℝ] E,
    |r| ≤ R → X.IsSymmetric → Y.IsSymmetric →
    (∀ h k, -(3 * α) * (‖h‖ ^ 2 + ‖k‖ ^ 2) ≤ ⟪X h, h⟫ - ⟪Y k, k⟫ ∧
      ⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3 * α * ‖h - k‖ ^ 2) →
    α * ‖x - y‖ ^ 2 + ‖x - y‖ ≤ δ → F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤ ε

/-- **The comparison principle for viscosity solutions.** Let `F` be continuous with
`γ (r - s) ≤ F (x, r, p, X) - F (x, s, p, X)` for `s ≤ r`, `x ∈ Ω` and some `γ > 0`, and let it
satisfy the structure condition in the open set `Ω`. If `Ω` is unbounded, a penalty is needed: a
`C²` function `ψ` that tends to infinity at infinity on the closure of `Ω`, such that adding `β Dψ`
and `β D²ψ` to the derivatives lowers `F` by at most `ε` for all small `β > 0`, uniformly in
`x ∈ Ω`, `p`, symmetric `X` and `|r| ≤ R`. Let `u` be a subsolution and `v` a supersolution in `Ω`,
`u` upper semicontinuous and bounded above and `v` lower semicontinuous and bounded below on the
closure. If `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem IsViscositySubsolution.le_of_structure_condition (hΩ : IsOpen Ω)
    (hF : Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hγ : 0 < γ)
    (hmono : ∀ x ∈ Ω, ∀ r s p X, s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    (hstruct : StructureCondition F Ω)
    {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ' : Tendsto ψ (cocompact E ⊓ 𝓟 (closure Ω)) atTop)
    (hpert : ∀ R, ∀ ε > 0, ∀ᶠ β in 𝓝[>] (0 : ℝ), ∀ x ∈ Ω, ∀ r p, ∀ X : E →L[ℝ] E, |r| ≤ R →
      X.IsSymmetric → F x r p X - F x r (p + β • ∇ ψ x) (X + β • fderiv ℝ (∇ ψ) x) ≤ ε)
    (hu : IsViscositySubsolution F Ω u) (hv : IsViscositySupersolution F Ω v)
    (hu' : UpperSemicontinuousOn u (closure Ω)) (hv' : LowerSemicontinuousOn v (closure Ω))
    (hub : BddAbove (u '' closure Ω)) (hvb : BddBelow (v '' closure Ω))
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) {x : E} (hx : x ∈ closure Ω) : u x ≤ v x := by
  by_contra! hlt
  set θ := u x - v x with hθ
  have hθ0 : 0 < θ := sub_pos.2 hlt
  obtain ⟨M, hM⟩ := hub
  obtain ⟨m, hm⟩ := id hvb
  have hM (y : E) (hy : y ∈ closure Ω) : u y ≤ M := hM (mem_image_of_mem u hy)
  have hm (y : E) (hy : y ∈ closure Ω) : m ≤ v y := hm (mem_image_of_mem v hy)
  -- the least value of the penalty
  obtain ⟨z₀, -, hz₀⟩ := hψ.continuous.continuousOn.exists_isMinOn' isClosed_closure hx
    (hψ'.eventually_ge_atTop (ψ x))
  have hz₀ (y : E) (hy : y ∈ closure Ω) : ψ z₀ ≤ ψ y := hz₀ hy
  -- a small multiple of it
  set R := max |m| |M|
  have hβlim : Tendsto (fun β : ℝ ↦ β * (ψ x - ψ z₀)) (𝓝[>] 0) (𝓝 0) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  obtain ⟨β, hβ, hβθ, hβ0⟩ := ((hpert R (γ * θ / 8) (by positivity)).and
    ((hβlim.eventually_le_const (half_pos hθ0)).and self_mem_nhdsWithin)).exists
  have hβ0 : 0 < β := hβ0
  let U : E → ℝ := fun y ↦ u y - β * ψ y
  have hUu : UpperSemicontinuousOn U (closure Ω) := by
    have h1 : Continuous fun y ↦ -(β * ψ y) := by have := hψ.continuous; fun_prop
    simp only [U, sub_eq_add_neg]
    exact hu'.add h1.continuousOn.upperSemicontinuousOn
  have hUb (c : ℝ) : IsBounded {y ∈ closure Ω | c ≤ U y} := by
    have h1 := hψ'.eventually_gt_atTop ((M - c) / β)
    obtain ⟨K, hK, hKψ⟩ := (hasBasis_cocompact.inf_principal _).eventually_iff.1 h1
    refine hK.isBounded.subset fun y hy ↦ by_contra fun hyK ↦ ?_
    have h2 : (M - c) / β < ψ y := hKψ ⟨hyK, hy.1⟩
    rw [div_lt_iff₀ hβ0] at h2
    have h3 : c ≤ u y - β * ψ y := hy.2
    linarith [hM y hy.1]
  obtain ⟨α, a, b, z, hz, hmax, -, ha, hb, hpen, hzmax⟩ :=
    exists_seq_isMaxOn_sub_penalty isClosed_closure ⟨x, hx⟩ hUu hv' hUb hvb
  -- the values stay away from each other
  have hval {y y' : E} (hy : y ∈ closure Ω) (h : U x - v x ≤ U y - v y') : θ / 2 ≤ u y - v y' := by
    have h1 : β * ψ z₀ ≤ β * ψ y := mul_le_mul_of_nonneg_left (hz₀ y hy) hβ0.le
    simp only [U] at h
    linarith
  have hzΩ : z ∈ Ω := by
    by_contra h
    have h1 := hval hz (hzmax hx)
    have h2 := hbd z (by rw [hΩ.frontier_eq]; exact ⟨hz, h⟩)
    linarith
  obtain ⟨δ, hδ, hδF⟩ := hstruct R (γ * θ / 8) (by positivity)
  have hsmall : Tendsto (fun n ↦ α n * ‖a n - b n‖ ^ 2 + ‖a n - b n‖) atTop (𝓝 0) := by
    simpa using hpen.add (ha.sub hb).norm
  obtain ⟨n, haΩ, hbΩ, hn⟩ := ((ha.eventually (hΩ.mem_nhds hzΩ)).and
    ((hb.eventually (hΩ.mem_nhds hzΩ)).and (hsmall.eventually_le_const hδ))).exists
  obtain ⟨hα, hac, hbc, hab⟩ := hmax n
  -- Ishii's lemma
  obtain ⟨X, Y, hX, hY, -, hXY⟩ := exists_mem_closedSuperjet_closedSubjet_of_isLocalMaxOn
    hΩ.isLocallyClosed hΩ.isLocallyClosed (hUu.mono subset_closure) hv.1 hα haΩ hbΩ
    ((hab.of_subset (prod_mono subset_closure subset_closure)).isLocalMaxOn)
  have hX' := add_mem_closedSuperjet hX ((contDiff_const (c := β)).mul hψ).contDiffAt
  have hgrad : ∇ (fun y ↦ β * ψ y) = β • ∇ ψ := funext fun y ↦ by
    rw [Pi.smul_apply, gradient, gradient, fderiv_const_mul (hψ.differentiable (by simp) y),
      map_smul]
  have hψd : DifferentiableAt ℝ (∇ ψ) (a n) :=
    hψ.contDiffAt.eventually_hasGradientAt_and_hasFDerivAt.2.differentiableAt
  rw [hgrad, fderiv_const_smul hψd] at hX'
  simp only [U, sub_add_cancel] at hX'
  have h1 := ((isViscositySubsolution_iff_closedSuperjet hF.lowerSemicontinuous).1 hu).2 _ haΩ _ hX'
  have h2 := ((isViscositySupersolution_iff_closedSubjet hF.upperSemicontinuous).1 hv).2 _ hbΩ _ hY
  have h3 : θ / 2 ≤ u (a n) - v (b n) := by
    refine hval hac ?_
    have h4 := hab (⟨hx, hx⟩ : (x, x) ∈ closure Ω ×ˢ closure Ω)
    have h5 : 0 ≤ α n / 2 * ‖a n - b n‖ ^ 2 := by positivity
    simp only [mem_ofPred_eq, sub_self, norm_zero] at h4
    linarith
  have hr : |v (b n)| ≤ R := abs_le_max_abs_abs (hm _ hbc) (by linarith [hM _ hac])
  have hXs := isSymmetric_of_mem_closedSuperjet hX
  have hYs : Y.IsSymmetric := fun s t ↦ by simpa using isSymmetric_of_mem_closedSuperjet hY s t
  have h4 := hmono _ haΩ (u (a n)) (v (b n)) (α n • (a n - b n) + β • ∇ ψ (a n))
    (X + β • fderiv ℝ (∇ ψ) (a n)) (by linarith)
  have h5 := hβ _ haΩ (v (b n)) (α n • (a n - b n)) X hr hXs
  have h6 := hδF _ hα _ haΩ _ hbΩ (v (b n)) X Y hr hXs hYs hXY hn
  have h7 : γ * (θ / 2) ≤ γ * (u (a n) - v (b n)) := mul_le_mul_of_nonneg_left h3 hγ.le
  simp only [Pi.smul_apply] at h1
  nlinarith [mul_pos hγ hθ0]

/-- **Comparison on a bounded open set** (User's Guide, Theorem 3.3). Let `F` be continuous with
`γ (r - s) ≤ F (x, r, p, X) - F (x, s, p, X)` for `s ≤ r`, `x ∈ Ω` and some `γ > 0`, and let it
satisfy the structure condition in the bounded open set `Ω`. If `u` is a subsolution and `v` a
supersolution in `Ω`, upper and lower semicontinuous on the closure, and `u ≤ v` on the boundary,
then `u ≤ v` on the closure. -/
theorem IsViscositySubsolution.le_of_isBounded (hΩ : IsOpen Ω) (hΩ' : IsBounded Ω)
    (hF : Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hγ : 0 < γ)
    (hmono : ∀ x ∈ Ω, ∀ r s p X, s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    (hstruct : StructureCondition F Ω)
    (hu : IsViscositySubsolution F Ω u) (hv : IsViscositySupersolution F Ω v)
    (hu' : UpperSemicontinuousOn u (closure Ω)) (hv' : LowerSemicontinuousOn v (closure Ω))
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) {x : E} (hx : x ∈ closure Ω) : u x ≤ v x := by
  have hK : IsCompact (closure Ω) := hΩ'.isCompact_closure
  have hbot : cocompact E ⊓ 𝓟 (closure Ω) = ⊥ :=
    disjoint_iff.1 (disjoint_principal_right.2 hK.compl_mem_cocompact)
  refine hu.le_of_structure_condition hΩ hF hγ hmono hstruct (ψ := fun _ ↦ 0) contDiff_const
    (hbot ▸ tendsto_bot) (fun R ε hε ↦ Eventually.of_forall fun β x _ r p X _ _ ↦ ?_) hv hu' hv'
    (hu'.bddAbove_of_isCompact hK) (hv'.bddBelow_of_isCompact hK) hbd hx
  simpa [gradient_fun_const'] using hε.le

omit [FiniteDimensional ℝ E] in
/-- The gradient of `log (1 + ‖x‖ ^ 2)`. -/
theorem gradient_log_one_add_norm_sq [CompleteSpace E] (x : E) :
    ∇ (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x = (2 * (1 + ‖x‖ ^ 2)⁻¹) • x := by
  have h1 : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1
  refine HasGradientAt.gradient (hasGradientAt_iff_hasFDerivAt.2 ?_)
  refine (h1.log (by positivity)).congr_fderiv ?_
  ext h
  simp
  ring

omit [FiniteDimensional ℝ E] in
/-- The first derivative of `log (1 + ‖x‖ ^ 2)` is at most `4 / (1 + ‖x‖)`. -/
theorem norm_gradient_log_one_add_norm_sq_mul_le [CompleteSpace E] (x : E) :
    ‖∇ (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x‖ * (1 + ‖x‖) ≤ 4 := by
  have h1 : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [gradient_log_one_add_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity),
    show 2 * (1 + ‖x‖ ^ 2)⁻¹ * ‖x‖ * (1 + ‖x‖) = 2 * ‖x‖ * (1 + ‖x‖) / (1 + ‖x‖ ^ 2) by ring,
    div_le_iff₀ h1]
  nlinarith [sq_nonneg (‖x‖ - 1)]

omit [FiniteDimensional ℝ E] in
/-- The second derivative of `log (1 + ‖x‖ ^ 2)` is at most `12 / (1 + ‖x‖) ^ 2`. -/
theorem norm_fderiv_gradient_log_one_add_norm_sq_mul_le [CompleteSpace E] (x : E) :
    ‖fderiv ℝ (∇ fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) x‖ * (1 + ‖x‖) ^ 2 ≤ 12 := by
  have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hsq : HasFDerivAt (fun y : E ↦ 1 + ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
    simpa [two_smul] using ((hasStrictFDerivAt_norm_sq x).hasFDerivAt).const_add 1
  have h1 : HasFDerivAt (fun y : E ↦ (2 * (1 + ‖y‖ ^ 2)⁻¹) • y)
      ((2 * (1 + ‖x‖ ^ 2)⁻¹) • ContinuousLinearMap.id ℝ E +
        ((2 : ℝ) • -((1 + ‖x‖ ^ 2) ^ 2)⁻¹ • (2 : ℝ) • innerSL ℝ x).smulRight x) x :=
    (((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hsq).const_mul 2).smul (hasFDerivAt_id x)
  rw [show ∇ (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) = _ from funext gradient_log_one_add_norm_sq,
    h1.fderiv]
  have h2 : ‖(2 * (1 + ‖x‖ ^ 2)⁻¹) • ContinuousLinearMap.id ℝ E +
      ((2 : ℝ) • -((1 + ‖x‖ ^ 2) ^ 2)⁻¹ • (2 : ℝ) • innerSL ℝ x).smulRight x‖ ≤
      6 / (1 + ‖x‖ ^ 2) := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_
    have h3 := abs_real_inner_le_norm x h
    have h4 : ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) ≤ 1 := (div_le_one hpos).2 (by linarith)
    calc _ ≤ ‖(2 * (1 + ‖x‖ ^ 2)⁻¹) • h‖ +
          ‖(2 * (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫))) • x‖ := by
            refine (norm_add_le _ _).trans (le_of_eq ?_)
            simp
      _ = 2 / (1 + ‖x‖ ^ 2) * ‖h‖ + 4 / (1 + ‖x‖ ^ 2) ^ 2 * |⟪x, h⟫| * ‖x‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
              show 2 * (-((1 + ‖x‖ ^ 2) ^ 2)⁻¹ * (2 * ⟪x, h⟫)) =
                -(4 / (1 + ‖x‖ ^ 2) ^ 2 * ⟪x, h⟫) by ring, abs_neg, abs_mul,
              abs_of_nonneg (a := 4 / (1 + ‖x‖ ^ 2) ^ 2) (by positivity)]
            ring
      _ ≤ 2 / (1 + ‖x‖ ^ 2) * ‖h‖ + 4 / (1 + ‖x‖ ^ 2) ^ 2 * (‖x‖ * ‖h‖) * ‖x‖ := by gcongr
      _ = (2 + 4 * (‖x‖ ^ 2 / (1 + ‖x‖ ^ 2))) / (1 + ‖x‖ ^ 2) * ‖h‖ := by
            field_simp
      _ ≤ 6 / (1 + ‖x‖ ^ 2) * ‖h‖ := by gcongr; linarith
  calc _ ≤ 6 / (1 + ‖x‖ ^ 2) * (1 + ‖x‖) ^ 2 := by gcongr
    _ ≤ 12 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
      nlinarith [sq_nonneg (‖x‖ - 1)]

/-- **Comparison for an operator that is uniformly continuous in the derivatives**, on any open set.
Let `F` be continuous with `γ (r - s) ≤ F (x, r, p, X) - F (x, s, p, X)` for `s ≤ r`, `x ∈ Ω` and
some `γ > 0`, and let it satisfy the structure condition in the open set `Ω`. Let
`F (x, r, p, X) - F (x, r, p + q, X + Z)` be small if `‖q‖ * (1 + ‖x‖)` and `‖Z‖ * (1 + ‖x‖) ^ 2`
are small, uniformly in `x ∈ Ω`, `p`, symmetric `X` and `|r| ≤ R`; the weights allow for a drift and
a volatility of linear growth. Let `u` be a subsolution and `v` a supersolution in `Ω`, `u` upper
semicontinuous and bounded above and `v` lower semicontinuous and bounded below on the closure. If
`u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem IsViscositySubsolution.le_of_forall_exists_sub_le (hΩ : IsOpen Ω)
    (hF : Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦ F z.1 z.2.1 z.2.2.1 z.2.2.2)
    (hγ : 0 < γ)
    (hmono : ∀ x ∈ Ω, ∀ r s p X, s ≤ r → γ * (r - s) ≤ F x r p X - F x s p X)
    (hstruct : StructureCondition F Ω)
    (hunif : ∀ R, ∀ ε > 0, ∃ δ > 0, ∀ x ∈ Ω, ∀ r p q, ∀ X Z : E →L[ℝ] E, |r| ≤ R →
      X.IsSymmetric → ‖q‖ * (1 + ‖x‖) ≤ δ → ‖Z‖ * (1 + ‖x‖) ^ 2 ≤ δ →
      F x r p X - F x r (p + q) (X + Z) ≤ ε)
    (hu : IsViscositySubsolution F Ω u) (hv : IsViscositySupersolution F Ω v)
    (hu' : UpperSemicontinuousOn u (closure Ω)) (hv' : LowerSemicontinuousOn v (closure Ω))
    (hub : BddAbove (u '' closure Ω)) (hvb : BddBelow (v '' closure Ω))
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) {x : E} (hx : x ∈ closure Ω) : u x ≤ v x := by
  have hψ : ContDiff ℝ 2 fun y : E ↦ Real.log (1 + ‖y‖ ^ 2) :=
    (contDiff_const.add (contDiff_norm_sq ℝ)).log fun y ↦ by positivity
  have hψ' : Tendsto (fun y : E ↦ Real.log (1 + ‖y‖ ^ 2)) (cocompact E) atTop :=
    Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop))
  refine hu.le_of_structure_condition hΩ hF hγ hmono hstruct hψ (hψ'.mono_left inf_le_left)
    (fun R ε hε ↦ ?_) hv hu' hv' hub hvb hbd hx
  obtain ⟨δ, hδ, h⟩ := hunif R ε hε
  filter_upwards [Ioo_mem_nhdsGT (show 0 < δ / 12 by positivity)] with β hβ x hx r p X hr hX
  refine h x hx r p _ X _ hr hX ?_ ?_ <;>
    rw [norm_smul, Real.norm_of_nonneg hβ.1.le, mul_assoc]
  · nlinarith [hβ.1, hβ.2, norm_gradient_log_one_add_norm_sq_mul_le x]
  · nlinarith [hβ.1, hβ.2, norm_fderiv_gradient_log_one_add_norm_sq_mul_le x]

end Principle

/-! ### Second-order operators -/

/-- A family of `K`-Lipschitz functions which is bounded at `0` has at most linear growth, uniformly
in the family. -/
theorem _root_.LipschitzWith.exists_norm_le_mul_one_add_norm {ι V W : Type*}
    [SeminormedAddCommGroup V] [SeminormedAddCommGroup W] {K : ℝ≥0} {g : ι → V → W}
    (hg : ∀ i, LipschitzWith K (g i)) (hg₀ : BddAbove (range fun i ↦ ‖g i 0‖)) :
    ∃ S, 0 ≤ S ∧ ∀ i x, ‖g i x‖ ≤ S * (1 + ‖x‖) := by
  obtain ⟨S, hS⟩ := hg₀
  refine ⟨max |S| K, by positivity, fun i x ↦ ?_⟩
  have h1 := (hg i).norm_sub_le x 0
  have h2 : ‖g i 0‖ ≤ |S| := (hS (mem_range_self i)).trans (le_abs_self S)
  have h3 := norm_le_norm_add_norm_sub' (g i x) (g i 0)
  rw [sub_zero] at h1
  nlinarith [le_max_left |S| (K : ℝ), le_max_right |S| (K : ℝ), norm_nonneg x]

/-- **The supremum of an equicontinuous family of real functions is continuous**, if the family is
bounded above at every point. -/
theorem _root_.Equicontinuous.continuous_ciSup {ι Z : Type*} [TopologicalSpace Z] {g : ι → Z → ℝ}
    (hg : Equicontinuous g) (hb : ∀ z, BddAbove (range fun i ↦ g i z)) :
    Continuous fun z ↦ ⨆ i, g i z := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simpa using continuous_const
  refine continuous_iff_continuousAt.2 fun z ↦ Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  filter_upwards [Metric.equicontinuousAt_iff_right.1 (hg z) (ε / 2) (half_pos hε)] with y hy
  rw [Real.dist_eq]
  refine (abs_sub_le_iff.2 ⟨sub_le_iff_le_add.2 (ciSup_le fun i ↦ ?_),
    sub_le_iff_le_add.2 (ciSup_le fun i ↦ ?_)⟩).trans_lt (half_lt_self hε)
  · linarith [(abs_lt.1 (hy i)).1, le_ciSup (hb z) i]
  · linarith [(abs_lt.1 (hy i)).2, le_ciSup (hb y) i]

variable {G A : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

/-- The trace of `S Tᵀ X` is the sum of the numbers `⟪X (S (e i)), T (e i)⟫`, for an orthonormal
basis `e`. -/
theorem _root_.ContinuousLinearMap.trace_comp_adjoint_comp {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ G) (S T : G →L[ℝ] E) (X : E →L[ℝ] E) :
    (S ∘L T† ∘L X).toLinearMap.trace ℝ E = ∑ i, ⟪X (S (e i)), T (e i)⟫ := by
  have h1 : (S ∘L T† ∘L X).toLinearMap = S.toLinearMap ∘ₗ (T† ∘L X).toLinearMap := rfl
  rw [h1, LinearMap.trace_comp_comm', LinearMap.trace_eq_sum_inner _ e]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- The trace of `S Tᵀ X` is at most the dimension of the domain of `S` and `T` times the norms. -/
theorem _root_.ContinuousLinearMap.abs_trace_comp_adjoint_comp_le (S T : G →L[ℝ] E)
    (X : E →L[ℝ] E) :
    |(S ∘L T† ∘L X).toLinearMap.trace ℝ E| ≤ Module.finrank ℝ G * (‖X‖ * ‖S‖ * ‖T‖) := by
  let e := stdOrthonormalBasis ℝ G
  rw [ContinuousLinearMap.trace_comp_adjoint_comp e]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ (‖X‖ * ‖S‖ * ‖T‖) fun i _ ↦ ?_).trans (by simp))
  have hle (S : G →L[ℝ] E) : ‖S (e i)‖ ≤ ‖S‖ := by simpa using S.le_opNorm (e i)
  refine (abs_real_inner_le_norm _ _).trans ?_
  gcongr
  · exact (X.le_opNorm _).trans (by gcongr; exact hle S)
  · exact hle T

/-- The trace of `S Sᵀ X` is locally Lipschitz in `S` and `X`. -/
theorem _root_.ContinuousLinearMap.abs_trace_comp_adjoint_comp_sub_le (S S' : G →L[ℝ] E)
    (X X' : E →L[ℝ] E) :
    |(S' ∘L S'† ∘L X').toLinearMap.trace ℝ E - (S ∘L S† ∘L X).toLinearMap.trace ℝ E| ≤
      Module.finrank ℝ G *
        (‖X' - X‖ * ‖S'‖ ^ 2 + ‖X‖ * ‖S' - S‖ * (‖S'‖ + ‖S‖)) := by
  have h1 : (S' ∘L S'† ∘L X').toLinearMap.trace ℝ E - (S ∘L S† ∘L X).toLinearMap.trace ℝ E =
      (S' ∘L S'† ∘L (X' - X)).toLinearMap.trace ℝ E + (S' ∘L (S' - S)† ∘L X).toLinearMap.trace ℝ E +
        ((S' - S) ∘L S† ∘L X).toLinearMap.trace ℝ E := by
    simp only [ContinuousLinearMap.trace_comp_adjoint_comp (stdOrthonormalBasis ℝ G),
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [sub_apply, map_sub, inner_sub_left, inner_sub_right]
    ring
  rw [h1]
  refine (abs_add_three _ _ _).trans ?_
  linarith [S'.abs_trace_comp_adjoint_comp_le S' (X' - X),
    S'.abs_trace_comp_adjoint_comp_le (S' - S) X, (S' - S).abs_trace_comp_adjoint_comp_le S X]

/-- The value at `(x, r, p, X)` of the **second-order operator of a diffusion** with drift `b`,
volatility `σ`, discount rate `c` and running reward `f`:
`⟪b x, p⟫ + tr (σ x (σ x)ᵀ X) / 2 - c x * r + f x`. The columns of `σ x` are the vectors `σ x e` for
`e` in the space `G` of the noise.

This is the generator with discount and reward, and it increases in `X`. The degenerate elliptic
operator of the definitions is its negative: the equation `c u - L u - f = 0` is the one of
`hjbOperator` with a single control. For `c = f = 0`, at the derivatives of a `C²` function, it is
the generator that Itô's formula uses (`diffusionOperator_eq_zakaiGenerator`,
`zakaiGenerator_eq_generator`). -/
noncomputable def diffusionOperator (b : E → E) (σ : E → G →L[ℝ] E) (c f : E → ℝ) (x : E) (r : ℝ)
    (p : E) (X : E →L[ℝ] E) : ℝ :=
  ⟪b x, p⟫ + (σ x ∘L (σ x)† ∘L X).toLinearMap.trace ℝ E / 2 - c x * r + f x

/-- The **Hamilton–Jacobi–Bellman operator** of a family of controlled diffusions with an arbitrary
index set `A` of controls, `F (x, r, p, X)` being
`-sup_a (⟪b_a x, p⟫ + tr (σ_a x (σ_a x)ᵀ X) / 2 - c_a x * r + f_a x)`. The equation
`F (x, u, Du, D²u) = 0` is the one of the problem to maximise the discounted running reward. If the
supremum is infinite or there is no control, the value is `0` and has no meaning. -/
noncomputable def hjbOperator (b : A → E → E) (σ : A → E → G →L[ℝ] E) (c f : A → E → ℝ) (x : E)
    (r : ℝ) (p : E) (X : E →L[ℝ] E) : ℝ :=
  -⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x r p X

section OneControl

variable {b : E → E} {σ : E → G →L[ℝ] E} {c f : E → ℝ} {K : ℝ≥0}

/-- The estimate behind the structure condition, for one diffusion with `K`-Lipschitz `b` and `σ`:
if `⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3α ‖h - k‖ ^ 2`, then the values of the operator at `(x, r, α (x - y), X)`
and `(y, r, α (x - y), Y)` differ by at most a multiple of `α * ‖x - y‖ ^ 2` and the differences of
`c` and `f`. -/
theorem diffusionOperator_sub_le (hb : LipschitzWith K b) (hσ : LipschitzWith K σ) {α : ℝ}
    (hα : 0 ≤ α) {X Y : E →L[ℝ] E} (hXY : ∀ h k, ⟪X h, h⟫ - ⟪Y k, k⟫ ≤ 3 * α * ‖h - k‖ ^ 2)
    (x y : E) (r : ℝ) :
    diffusionOperator b σ c f x r (α • (x - y)) X - diffusionOperator b σ c f y r (α • (x - y)) Y ≤
      (K + 3 / 2 * Module.finrank ℝ G * K ^ 2) * (α * ‖x - y‖ ^ 2) + |c x - c y| * |r| +
        |f x - f y| := by
  let e := stdOrthonormalBasis ℝ G
  have h1 : ⟪b x, α • (x - y)⟫ - ⟪b y, α • (x - y)⟫ ≤ K * (α * ‖x - y‖ ^ 2) := by
    rw [← inner_sub_left, inner_smul_right]
    have h2 := real_inner_le_norm (b x - b y) (x - y)
    have h3 := mul_le_mul_of_nonneg_right (hb.norm_sub_le x y) (norm_nonneg (x - y))
    calc _ ≤ α * (K * ‖x - y‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left (h2.trans h3) hα
      _ = _ := by ring
  have h2 : (σ x ∘L (σ x)† ∘L X).toLinearMap.trace ℝ E -
      (σ y ∘L (σ y)† ∘L Y).toLinearMap.trace ℝ E ≤
        Module.finrank ℝ G * (3 * α * (K * ‖x - y‖) ^ 2) := by
    rw [ContinuousLinearMap.trace_comp_adjoint_comp e,
      ContinuousLinearMap.trace_comp_adjoint_comp e, ← Finset.sum_sub_distrib]
    refine (Finset.sum_le_card_nsmul _ _ (3 * α * (K * ‖x - y‖) ^ 2) fun i _ ↦ ?_).trans
      (by simp)
    refine (hXY _ _).trans ?_
    have h3 : ‖σ x (e i) - σ y (e i)‖ ≤ K * ‖x - y‖ := by
      rw [← sub_apply]
      refine ((σ x - σ y).le_opNorm (e i)).trans ?_
      simpa using hσ.norm_sub_le x y
    gcongr
  have h3 : -((c x - c y) * r) ≤ |c x - c y| * |r| := by
    rw [← abs_mul]
    exact neg_le_abs _
  have h4 := le_abs_self (f x - f y)
  simp only [diffusionOperator]
  linarith

/-- The operator is affine in the derivatives. -/
theorem diffusionOperator_add (x : E) (r : ℝ) (p q : E) (X Z : E →L[ℝ] E) :
    diffusionOperator b σ c f x r (p + q) (X + Z) = diffusionOperator b σ c f x r p X +
      (⟪b x, q⟫ + (σ x ∘L (σ x)† ∘L Z).toLinearMap.trace ℝ E / 2) := by
  simp only [diffusionOperator, inner_add_right, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add]
  ring

/-- **The operator at the derivatives of a `C²` function**: for an orthonormal basis `e` of the
space of the noise it is `Dφ x (b x) + ∑ i, D²φ x (σ x (e i), σ x (e i)) / 2 - c x * r + f x`, with
the derivatives `fderiv` in place of the gradient and the operator of the second derivative. -/
theorem diffusionOperator_gradient {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ G) {φ : E → ℝ}
    {x : E} (hφ : ContDiffAt ℝ 2 φ x) (r : ℝ) :
    diffusionOperator b σ c f x r (∇ φ x) (fderiv ℝ (∇ φ) x) =
      fderiv ℝ φ x (b x) + (∑ i, fderiv ℝ (fderiv ℝ φ) x (σ x (e i)) (σ x (e i))) / 2 - c x * r +
        f x := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h2 (h k : E) : ⟪fderiv ℝ (∇ φ) x h, k⟫ = fderiv ℝ (fderiv ℝ φ) x h k := by
    have h3 := ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.hasFDerivAt.comp x
      h1.hasFDerivAt).fderiv
    change fderiv ℝ (∇ φ) x = _ at h3
    simp [h3]
  simp only [diffusionOperator, ContinuousLinearMap.trace_comp_adjoint_comp e, h2]
  rw [real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]

end OneControl

/-! ### The Hamilton–Jacobi–Bellman operator -/

section Family

variable {b : A → E → E} {σ : A → E → G →L[ℝ] E} {c f : A → E → ℝ} {K : ℝ≥0} {δ : ℝ}

/-- At a fixed point the values `diffusionOperator (b a) (σ a) (c a) (f a) x r p X` are bounded
above in `a` if `b a x`, `σ a x` and `c a x` are bounded and `f a x` is bounded above. -/
theorem bddAbove_range_diffusionOperator {x : E} (hb : BddAbove (range fun a ↦ ‖b a x‖))
    (hσ : BddAbove (range fun a ↦ ‖σ a x‖)) (hc : BddAbove (range fun a ↦ |c a x|))
    (hf : BddAbove (range fun a ↦ f a x)) (r : ℝ) (p : E) (X : E →L[ℝ] E) :
    BddAbove (range fun a ↦ diffusionOperator (b a) (σ a) (c a) (f a) x r p X) := by
  obtain ⟨B, hB⟩ := hb
  obtain ⟨S, hS⟩ := hσ
  obtain ⟨C, hC⟩ := hc
  obtain ⟨M, hM⟩ := hf
  refine ⟨B * ‖p‖ + Module.finrank ℝ G * (‖X‖ * S ^ 2) / 2 + C * |r| + M,
    forall_mem_range.2 fun a ↦ ?_⟩
  have h1 : ⟪b a x, p⟫ ≤ B * ‖p‖ := (real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (hB (mem_range_self a)) (norm_nonneg p))
  have h2 : (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E ≤
      Module.finrank ℝ G * (‖X‖ * S ^ 2) := by
    have h3 : ‖σ a x‖ ≤ S := hS (mem_range_self a)
    refine (le_abs_self _).trans (((σ a x).abs_trace_comp_adjoint_comp_le (σ a x) X).trans ?_)
    rw [mul_assoc ‖X‖, ← sq]
    gcongr
  have h3 : -(c a x * r) ≤ C * |r| := (neg_le_abs _).trans (by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hC (mem_range_self a)) (abs_nonneg r))
  have h4 : f a x ≤ M := hM (mem_range_self a)
  simp only [diffusionOperator]
  linarith

/-- The operators `diffusionOperator (b a) (σ a) (c a) (f a)` are **equicontinuous** in all
variables together, if the `b a` and `σ a` are `K`-Lipschitz, the `c a` and `f a` are
equicontinuous, and `b a x`, `σ a x`, `c a x` are bounded in `a` for every `x`. -/
theorem equicontinuous_diffusionOperator (hb : ∀ a, LipschitzWith K (b a))
    (hb' : ∀ x, BddAbove (range fun a ↦ ‖b a x‖)) (hσ : ∀ a, LipschitzWith K (σ a))
    (hσ' : ∀ x, BddAbove (range fun a ↦ ‖σ a x‖)) (hc : Equicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ |c a x|)) (hf : Equicontinuous f) :
    Equicontinuous fun a (z : E × ℝ × E × (E →L[ℝ] E)) ↦
      diffusionOperator (b a) (σ a) (c a) (f a) z.1 z.2.1 z.2.2.1 z.2.2.2 := by
  rintro ⟨x₀, r₀, p₀, X₀⟩
  refine Metric.equicontinuousAt_iff_right.2 fun ε hε ↦ ?_
  obtain ⟨B, hB⟩ := hb' x₀
  obtain ⟨S, hS⟩ := hσ' x₀
  obtain ⟨C, hC⟩ := hc' x₀
  let g : E × ℝ × E × (E →L[ℝ] E) → ℝ := fun z ↦
    K * ‖z.1 - x₀‖ * ‖z.2.2.1‖ + B * ‖z.2.2.1 - p₀‖ +
      Module.finrank ℝ G * (‖z.2.2.2 - X₀‖ * (S + K * ‖z.1 - x₀‖) ^ 2 +
        ‖X₀‖ * (K * ‖z.1 - x₀‖) * ((S + K * ‖z.1 - x₀‖) + S)) / 2 + C * |z.2.1 - r₀|
  have hg : ∀ᶠ z in 𝓝 (x₀, r₀, p₀, X₀), g z < ε / 3 := by
    have h1 : Tendsto g (𝓝 (x₀, r₀, p₀, X₀)) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp [g])
    exact h1.eventually_lt_const (by positivity)
  have hfst : Tendsto (Prod.fst : E × ℝ × E × (E →L[ℝ] E) → E) (𝓝 (x₀, r₀, p₀, X₀)) (𝓝 x₀) :=
    continuous_fst.tendsto _
  have hc₀ := hfst.eventually (Metric.equicontinuousAt_iff_right.1 (hc x₀)
    (ε / (3 * (|r₀| + 1))) (by positivity))
  have hf₀ := hfst.eventually (Metric.equicontinuousAt_iff_right.1 (hf x₀) (ε / 3) (by positivity))
  have hr₀ : ∀ᶠ z : E × ℝ × E × (E →L[ℝ] E) in 𝓝 (x₀, r₀, p₀, X₀), |z.2.1| < |r₀| + 1 :=
    (Continuous.tendsto (f := fun z : E × ℝ × E × (E →L[ℝ] E) ↦ |z.2.1|) (by fun_prop)
      _).eventually_lt_const (lt_add_one _)
  filter_upwards [hg, hc₀, hf₀, hr₀] with ⟨x, r, p, X⟩ h1 h2 h3 h4 a
  have hBa : ‖b a x₀‖ ≤ B := hB (mem_range_self a)
  have hSa : ‖σ a x₀‖ ≤ S := hS (mem_range_self a)
  have hCa : |c a x₀| ≤ C := hC (mem_range_self a)
  have h2 := h2 a
  have h3 := h3 a
  rw [Real.dist_eq, abs_sub_comm] at h2 h3
  -- the drift
  have h5 : |⟪b a x, p⟫ - ⟪b a x₀, p₀⟫| ≤ K * ‖x - x₀‖ * ‖p‖ + B * ‖p - p₀‖ := by
    have h6 : ⟪b a x, p⟫ - ⟪b a x₀, p₀⟫ = ⟪b a x - b a x₀, p⟫ + ⟪b a x₀, p - p₀⟫ := by
      rw [inner_sub_left, inner_sub_right]
      ring
    rw [h6]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((hb a).norm_sub_le x x₀) (norm_nonneg p))
    · exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hBa (norm_nonneg _))
  -- the second-order term
  have h6 : |(σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E -
      (σ a x₀ ∘L (σ a x₀)† ∘L X₀).toLinearMap.trace ℝ E| ≤
      Module.finrank ℝ G * (‖X - X₀‖ * (S + K * ‖x - x₀‖) ^ 2 +
        ‖X₀‖ * (K * ‖x - x₀‖) * ((S + K * ‖x - x₀‖) + S)) := by
    have h7 := (hσ a).norm_sub_le x x₀
    have h8 : ‖σ a x‖ ≤ S + K * ‖x - x₀‖ :=
      (norm_le_norm_add_norm_sub' (σ a x) (σ a x₀)).trans (add_le_add hSa h7)
    refine ((σ a x₀).abs_trace_comp_adjoint_comp_sub_le (σ a x) X₀ X).trans ?_
    gcongr
  -- the discount
  have h7 : |c a x * r - c a x₀ * r₀| ≤ ε / 3 + C * |r - r₀| := by
    have h8 : c a x * r - c a x₀ * r₀ = (c a x - c a x₀) * r + c a x₀ * (r - r₀) := by ring
    rw [h8]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]
      calc _ ≤ ε / (3 * (|r₀| + 1)) * (|r₀| + 1) :=
            mul_le_mul h2.le (le_of_lt h4) (abs_nonneg r) (by positivity)
        _ = ε / 3 := by field_simp
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hCa (abs_nonneg _)
  rw [dist_comm, Real.dist_eq]
  simp only [diffusionOperator, g] at h1 ⊢
  rw [abs_lt] at h3 ⊢
  rw [abs_le] at h5 h6 h7
  constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2, h3.1, h3.2]

/-- **The Hamilton–Jacobi–Bellman operator is continuous** in all variables together, if the `b a`
and `σ a` are `K`-Lipschitz, the `c a` and `f a` are equicontinuous, and `b a x`, `σ a x`, `c a x`
are bounded in `a` and `f a x` is bounded above in `a`, for every `x`. -/
theorem continuous_hjbOperator (hb : ∀ a, LipschitzWith K (b a))
    (hb' : ∀ x, BddAbove (range fun a ↦ ‖b a x‖)) (hσ : ∀ a, LipschitzWith K (σ a))
    (hσ' : ∀ x, BddAbove (range fun a ↦ ‖σ a x‖)) (hc : Equicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ |c a x|)) (hf : Equicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x)) :
    Continuous fun z : E × ℝ × E × (E →L[ℝ] E) ↦
      hjbOperator b σ c f z.1 z.2.1 z.2.2.1 z.2.2.2 :=
  ((equicontinuous_diffusionOperator hb hb' hσ hσ' hc hc' hf).continuous_ciSup fun z ↦
    bddAbove_range_diffusionOperator (hb' z.1) (hσ' z.1) (hc' z.1) (hf' z.1) _ _ _).neg

/-- **The Hamilton–Jacobi–Bellman operator is degenerate elliptic**: it is antitone in the second
derivative for the Loewner order, if `b a x`, `σ a x`, `c a x` are bounded in `a` and `f a x` is
bounded above in `a`. -/
theorem antitone_hjbOperator {x : E} (hb : BddAbove (range fun a ↦ ‖b a x‖))
    (hσ : BddAbove (range fun a ↦ ‖σ a x‖)) (hc : BddAbove (range fun a ↦ |c a x|))
    (hf : BddAbove (range fun a ↦ f a x)) (r : ℝ) (p : E) :
    Antitone (hjbOperator b σ c f x r p) := by
  intro X Y hXY
  refine neg_le_neg (ciSup_mono (bddAbove_range_diffusionOperator hb hσ hc hf r p Y) fun a ↦ ?_)
  let e := stdOrthonormalBasis ℝ G
  simp only [diffusionOperator, ContinuousLinearMap.trace_comp_adjoint_comp e]
  gcongr with i
  have h1 := hXY.inner_nonneg_left (σ a x (e i))
  rw [sub_apply, inner_sub_left] at h1
  linarith

/-- **The Hamilton–Jacobi–Bellman operator satisfies the structure condition** on every set, if the
`b a` and `σ a` are `K`-Lipschitz, the `c a` and `f a` are uniformly equicontinuous, and `b a x`,
`σ a x`, `c a x` are bounded in `a` and `f a x` is bounded above in `a`, for every `x`. -/
theorem structureCondition_hjbOperator [Nonempty A] (hb : ∀ a, LipschitzWith K (b a))
    (hb' : ∀ x, BddAbove (range fun a ↦ ‖b a x‖)) (hσ : ∀ a, LipschitzWith K (σ a))
    (hσ' : ∀ x, BddAbove (range fun a ↦ ‖σ a x‖)) (hc : UniformEquicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ |c a x|)) (hf : UniformEquicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x)) (Ω : Set E) :
    StructureCondition (hjbOperator b σ c f) Ω := by
  intro R ε hε
  have hbdd (x : E) := bddAbove_range_diffusionOperator (hb' x) (hσ' x) (hc' x) (hf' x)
  set C : ℝ := K + 3 / 2 * Module.finrank ℝ G * K ^ 2
  have hC : 0 ≤ C := by positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformEquicontinuous_iff.1 hc (ε / (3 * (|R| + 1)))
    (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformEquicontinuous_iff.1 hf (ε / 3) (by positivity)
  refine ⟨min (min (δ₁ / 2) (δ₂ / 2)) (ε / (3 * (C + 1))), by positivity,
    fun α hα x _ y _ r X Y hr _ _ hXY hle ↦ ?_⟩
  have h3 : 0 ≤ α * ‖x - y‖ ^ 2 := by positivity
  have h4 := norm_nonneg (x - y)
  have h5 : dist x y < δ₁ := by
    rw [dist_eq_norm]
    linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) (ε / (3 * (C + 1))),
      min_le_left (δ₁ / 2) (δ₂ / 2)]
  have h6 : dist x y < δ₂ := by
    rw [dist_eq_norm]
    linarith [min_le_left (min (δ₁ / 2) (δ₂ / 2)) (ε / (3 * (C + 1))),
      min_le_right (δ₁ / 2) (δ₂ / 2)]
  have h7 : C * (α * ‖x - y‖ ^ 2) ≤ ε / 3 := by
    have h8 : α * ‖x - y‖ ^ 2 ≤ ε / (3 * (C + 1)) := by
      linarith [min_le_right (min (δ₁ / 2) (δ₂ / 2)) (ε / (3 * (C + 1)))]
    calc _ ≤ (C + 1) * (ε / (3 * (C + 1))) := mul_le_mul (by linarith) h8 h3 (by positivity)
      _ = ε / 3 := by field_simp
  have h8 : (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x r (α • (x - y)) X) ≤
      (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) y r (α • (x - y)) Y) + ε := by
    refine ciSup_le fun a ↦ ?_
    have h9 := le_ciSup (hbdd y r (α • (x - y)) Y) a
    have h10 := diffusionOperator_sub_le (c := c a) (f := f a) (hb a) (hσ a) hα.le
      (fun h k ↦ (hXY h k).2) x y r
    change _ ≤ C * (α * ‖x - y‖ ^ 2) + _ + _ at h10
    have h11 := h1 x y h5 a
    have h12 := h2 x y h6 a
    rw [Real.dist_eq] at h11 h12
    have h13 : |c a x - c a y| * |r| ≤ ε / 3 := by
      calc _ ≤ ε / (3 * (|R| + 1)) * (|R| + 1) := mul_le_mul h11.le
            (by linarith [le_abs_self R]) (abs_nonneg r) (by positivity)
        _ = ε / 3 := by field_simp
    linarith
  simp only [hjbOperator]
  linarith

/-- **Comparison for the Hamilton–Jacobi–Bellman equation** on an open set `Ω`:
`c u - sup_a (b_a · Du + tr (σ_a σ_aᵀ D²u) / 2 + f_a) = 0`, with `c_a` inside the supremum. The
functions `b a` and `σ a` are `K`-Lipschitz and bounded in `a` at the point `0`, so they may grow
linearly; `c a` and `f a` are uniformly equicontinuous and bounded above in `a` at every point, and
`c a ≥ δ > 0`. The volatility may vanish. Let `u` be a viscosity subsolution and `v` a viscosity
supersolution in `Ω`, `u` upper semicontinuous and bounded above and `v` lower semicontinuous and
bounded below on the closure. If `u ≤ v` on the boundary, then `u ≤ v` on the closure. -/
theorem IsViscositySubsolution.le_of_hjbOperator [Nonempty A] {Ω : Set E} (hΩ : IsOpen Ω)
    (hδ : 0 < δ) (hb : ∀ a, LipschitzWith K (b a)) (hb₀ : BddAbove (range fun a ↦ ‖b a 0‖))
    (hσ : ∀ a, LipschitzWith K (σ a)) (hσ₀ : BddAbove (range fun a ↦ ‖σ a 0‖))
    (hcδ : ∀ a x, δ ≤ c a x) (hc : UniformEquicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ c a x)) (hf : UniformEquicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x))
    (hu : IsViscositySubsolution (hjbOperator b σ c f) Ω u)
    (hv : IsViscositySupersolution (hjbOperator b σ c f) Ω v)
    (hu' : UpperSemicontinuousOn u (closure Ω)) (hv' : LowerSemicontinuousOn v (closure Ω))
    (hub : BddAbove (u '' closure Ω)) (hvb : BddBelow (v '' closure Ω))
    (hbd : ∀ x ∈ frontier Ω, u x ≤ v x) {x : E} (hx : x ∈ closure Ω) : u x ≤ v x := by
  obtain ⟨B, hB, hbB⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hb hb₀
  obtain ⟨S, hS, hσS⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hσ hσ₀
  have hbx (x : E) : BddAbove (range fun a ↦ ‖b a x‖) :=
    ⟨B * (1 + ‖x‖), forall_mem_range.2 fun a ↦ hbB a x⟩
  have hσx (x : E) : BddAbove (range fun a ↦ ‖σ a x‖) :=
    ⟨S * (1 + ‖x‖), forall_mem_range.2 fun a ↦ hσS a x⟩
  have hcx (x : E) : BddAbove (range fun a ↦ |c a x|) := by
    simpa only [abs_of_nonneg (hδ.le.trans (hcδ _ x))] using hc' x
  have hbdd (x : E) := bddAbove_range_diffusionOperator (hbx x) (hσx x) (hcx x) (hf' x)
  refine hu.le_of_forall_exists_sub_le hΩ (continuous_hjbOperator hb hbx hσ hσx
    hc.equicontinuous hcx hf.equicontinuous hf') hδ (fun x _ r s p X hsr ↦ ?_)
    (structureCondition_hjbOperator hb hbx hσ hσx hc hcx hf hf' Ω)
    (fun R ε hε ↦ ?_) hv hu' hv' hub hvb hbd hx
  · -- the discount makes the operator increase
    have h1 : (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x r p X) ≤
        (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x s p X) - δ * (r - s) := by
      refine ciSup_le fun a ↦ ?_
      have h2 := le_ciSup (hbdd x s p X) a
      have h3 : δ * (r - s) ≤ c a x * (r - s) :=
        mul_le_mul_of_nonneg_right (hcδ a x) (sub_nonneg.2 hsr)
      simp only [diffusionOperator] at h2 ⊢
      linarith
    simp only [hjbOperator]
    linarith
  · -- small changes of the derivatives change the operator only a little
    set C : ℝ := B + Module.finrank ℝ G * S ^ 2 / 2
    have hC : 0 ≤ C := by positivity
    refine ⟨ε / (C + 1), by positivity, fun x _ r p q X Z _ _ hq hZ ↦ ?_⟩
    have h1 : (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x r (p + q) (X + Z)) ≤
        (⨆ a, diffusionOperator (b a) (σ a) (c a) (f a) x r p X) + C * (ε / (C + 1)) := by
      refine ciSup_le fun a ↦ ?_
      rw [diffusionOperator_add]
      refine add_le_add (le_ciSup (hbdd x r p X) a) ?_
      have h2 : ⟪b a x, q⟫ ≤ B * (ε / (C + 1)) :=
        calc _ ≤ ‖b a x‖ * ‖q‖ := real_inner_le_norm _ _
          _ ≤ B * (1 + ‖x‖) * ‖q‖ := mul_le_mul_of_nonneg_right (hbB a x) (norm_nonneg _)
          _ = B * (‖q‖ * (1 + ‖x‖)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hq hB
      have h3 : (σ a x ∘L (σ a x)† ∘L Z).toLinearMap.trace ℝ E ≤
          Module.finrank ℝ G * (S ^ 2 * (ε / (C + 1))) := by
        refine (le_abs_self _).trans (((σ a x).abs_trace_comp_adjoint_comp_le (σ a x) Z).trans
          (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
        calc _ = ‖Z‖ * ‖σ a x‖ ^ 2 := by ring
          _ ≤ ‖Z‖ * (S * (1 + ‖x‖)) ^ 2 := by gcongr; exact hσS a x
          _ = S ^ 2 * (‖Z‖ * (1 + ‖x‖) ^ 2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hZ (sq_nonneg S)
      simp only [C]
      linarith
    have h2 : C * (ε / (C + 1)) ≤ ε := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    simp only [hjbOperator]
    linarith

/-- **Comparison for the Hamilton–Jacobi–Bellman equation on the whole space**, without a condition
at infinity other than boundedness. The functions `b a` and `σ a` are `K`-Lipschitz and bounded in
`a` at the point `0`; `c a` and `f a` are uniformly equicontinuous and bounded above in `a` at every
point, and `c a ≥ δ > 0`. Then a viscosity subsolution which is bounded above lies below every
viscosity supersolution which is bounded below. -/
theorem IsViscositySubsolution.le_of_hjbOperator_univ [Nonempty A]
    (hδ : 0 < δ) (hb : ∀ a, LipschitzWith K (b a)) (hb₀ : BddAbove (range fun a ↦ ‖b a 0‖))
    (hσ : ∀ a, LipschitzWith K (σ a)) (hσ₀ : BddAbove (range fun a ↦ ‖σ a 0‖))
    (hcδ : ∀ a x, δ ≤ c a x) (hc : UniformEquicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ c a x)) (hf : UniformEquicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x))
    (hu : IsViscositySubsolution (hjbOperator b σ c f) univ u)
    (hv : IsViscositySupersolution (hjbOperator b σ c f) univ v)
    (hub : BddAbove (range u)) (hvb : BddBelow (range v)) (x : E) : u x ≤ v x := by
  have h := hu.le_of_hjbOperator isOpen_univ hδ hb hb₀ hσ hσ₀ hcδ hc hc' hf hf' hv (x := x)
  simp only [closure_univ, image_univ, frontier_univ] at h
  exact h hu.1 hv.1 hub hvb (by simp) (mem_univ x)

/-- **Uniqueness for the Dirichlet problem** of the Hamilton–Jacobi–Bellman equation on an open set
`Ω`, under the hypotheses of the comparison theorem: two viscosity solutions in `Ω` which are
continuous and bounded on the closure and agree on the boundary agree on the closure. -/
theorem IsViscositySolution.eqOn_of_hjbOperator [Nonempty A] {Ω : Set E} (hΩ : IsOpen Ω)
    (hδ : 0 < δ) (hb : ∀ a, LipschitzWith K (b a)) (hb₀ : BddAbove (range fun a ↦ ‖b a 0‖))
    (hσ : ∀ a, LipschitzWith K (σ a)) (hσ₀ : BddAbove (range fun a ↦ ‖σ a 0‖))
    (hcδ : ∀ a x, δ ≤ c a x) (hc : UniformEquicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ c a x)) (hf : UniformEquicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x))
    (hu : IsViscositySolution (hjbOperator b σ c f) Ω u)
    (hv : IsViscositySolution (hjbOperator b σ c f) Ω v)
    (hu' : ContinuousOn u (closure Ω)) (hv' : ContinuousOn v (closure Ω))
    (hub : IsBounded (u '' closure Ω)) (hvb : IsBounded (v '' closure Ω))
    (hbd : EqOn u v (frontier Ω)) : EqOn u v (closure Ω) := fun _ hx ↦
  le_antisymm
    (hu.1.le_of_hjbOperator hΩ hδ hb hb₀ hσ hσ₀ hcδ hc hc' hf hf' hv.2 hu'.upperSemicontinuousOn
      hv'.lowerSemicontinuousOn hub.bddAbove hvb.bddBelow (fun _ hy ↦ (hbd hy).le) hx)
    (hv.1.le_of_hjbOperator hΩ hδ hb hb₀ hσ hσ₀ hcδ hc hc' hf hf' hu.2 hv'.upperSemicontinuousOn
      hu'.lowerSemicontinuousOn hvb.bddAbove hub.bddBelow (fun _ hy ↦ (hbd hy).ge) hx)

/-- **The Hamilton–Jacobi–Bellman equation has at most one bounded viscosity solution** on the whole
space, under the hypotheses of the comparison theorem. It is continuous by
`IsViscositySolution.continuousOn`. -/
theorem IsViscositySolution.eq_of_hjbOperator [Nonempty A]
    (hδ : 0 < δ) (hb : ∀ a, LipschitzWith K (b a)) (hb₀ : BddAbove (range fun a ↦ ‖b a 0‖))
    (hσ : ∀ a, LipschitzWith K (σ a)) (hσ₀ : BddAbove (range fun a ↦ ‖σ a 0‖))
    (hcδ : ∀ a x, δ ≤ c a x) (hc : UniformEquicontinuous c)
    (hc' : ∀ x, BddAbove (range fun a ↦ c a x)) (hf : UniformEquicontinuous f)
    (hf' : ∀ x, BddAbove (range fun a ↦ f a x))
    (hu : IsViscositySolution (hjbOperator b σ c f) univ u)
    (hv : IsViscositySolution (hjbOperator b σ c f) univ v)
    (hub : IsBounded (range u)) (hvb : IsBounded (range v)) : u = v := funext fun x ↦
  le_antisymm
    (hu.1.le_of_hjbOperator_univ hδ hb hb₀ hσ hσ₀ hcδ hc hc' hf hf' hv.2 hub.bddAbove hvb.bddBelow
      x)
    (hv.1.le_of_hjbOperator_univ hδ hb hb₀ hσ hσ₀ hcδ hc hc' hf hf' hu.2 hvb.bddAbove hub.bddBelow
      x)

/-- For a constant discount rate `δ` the operator is
`δ * r - sup_a (⟪b_a x, p⟫ + tr (σ_a x (σ_a x)ᵀ X) / 2 + f_a x)`, if `b a x` and `σ a x` are bounded
in `a` and `f a x` is bounded above in `a`. -/
theorem hjbOperator_const [Nonempty A] {x : E} (hb : BddAbove (range fun a ↦ ‖b a x‖))
    (hσ : BddAbove (range fun a ↦ ‖σ a x‖)) (hf : BddAbove (range fun a ↦ f a x)) (δ r : ℝ) (p : E)
    (X : E →L[ℝ] E) :
    hjbOperator b σ (fun _ _ ↦ δ) f x r p X =
      δ * r - ⨆ a, (⟪b a x, p⟫ + (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E / 2 + f a x) := by
  have h1 := bddAbove_range_diffusionOperator (c := fun _ _ ↦ 0) hb hσ (by simp) hf 0 p X
  simp only [diffusionOperator, mul_zero, sub_zero] at h1
  have h2 : (⨆ a, (⟪b a x, p⟫ + (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E / 2 + f a x)) -
      δ * r = ⨆ a, diffusionOperator (b a) (σ a) (fun _ ↦ δ) (f a) x r p X := by
    rw [ciSup_sub h1]
    refine iSup_congr fun a ↦ ?_
    simp only [diffusionOperator]
    ring
  rw [hjbOperator, ← h2, neg_sub]

/-- **Comparison for the discounted Hamilton–Jacobi–Bellman equation**
`δ u - sup_a (b_a · Du + tr (σ_a σ_aᵀ D²u) / 2 + f_a) = 0` on the whole space, with `δ > 0`. The
functions `b a` and `σ a` are `K`-Lipschitz and bounded in `a` at the point `0`, the `f a` are
uniformly equicontinuous and bounded above in `a` at every point; this holds if `b a`, `σ a` and
`f a` are bounded and Lipschitz, uniformly in `a`. Then a viscosity subsolution which is bounded
above lies below every viscosity supersolution which is bounded below. -/
theorem IsViscositySubsolution.le_of_discounted_hjb [Nonempty A] (hδ : 0 < δ)
    (hb : ∀ a, LipschitzWith K (b a)) (hb₀ : BddAbove (range fun a ↦ ‖b a 0‖))
    (hσ : ∀ a, LipschitzWith K (σ a)) (hσ₀ : BddAbove (range fun a ↦ ‖σ a 0‖))
    (hf : UniformEquicontinuous f) (hf' : ∀ x, BddAbove (range fun a ↦ f a x))
    (hu : IsViscositySubsolution (fun x r p X ↦ δ * r -
      ⨆ a, (⟪b a x, p⟫ + (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E / 2 + f a x)) univ u)
    (hv : IsViscositySupersolution (fun x r p X ↦ δ * r -
      ⨆ a, (⟪b a x, p⟫ + (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E / 2 + f a x)) univ v)
    (hub : BddAbove (range u)) (hvb : BddBelow (range v)) (x : E) : u x ≤ v x := by
  obtain ⟨B, -, hB⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hb hb₀
  obtain ⟨S, -, hS⟩ := LipschitzWith.exists_norm_le_mul_one_add_norm hσ hσ₀
  have h1 : hjbOperator b σ (fun _ _ ↦ δ) f = fun x r p X ↦ δ * r -
      ⨆ a, (⟪b a x, p⟫ + (σ a x ∘L (σ a x)† ∘L X).toLinearMap.trace ℝ E / 2 + f a x) := by
    funext x r p X
    exact hjbOperator_const ⟨B * (1 + ‖x‖), forall_mem_range.2 fun a ↦ hB a x⟩
      ⟨S * (1 + ‖x‖), forall_mem_range.2 fun a ↦ hS a x⟩ (hf' x) δ r p X
  rw [← h1] at hu hv
  exact hu.le_of_hjbOperator_univ hδ hb hb₀ hσ hσ₀ (fun _ _ ↦ le_rfl)
    (UniformEquicontinuous.comp (F := fun (_ : Unit) (_ : E) ↦ δ)
      (uniformEquicontinuous_unique.2 uniformContinuous_const) fun _ : A ↦ ())
    (fun x ↦ ⟨δ, forall_mem_range.2 fun _ ↦ le_rfl⟩) hf hf' hv hub hvb x

end Family

end MathFinLib
