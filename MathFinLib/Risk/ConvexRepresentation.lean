/-
Copyright (c) 2026 axknxla, Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla, Raphael Coelho
-/
module

public import MathFinLib.Probability.Analysis.BoundedConvergenceCone
public import MathFinLib.Risk.Coherent
public import Mathlib.Data.EReal.Operations

import MathFinLib.Probability.Analysis.KreinSmulianCone

/-!
# Representation of convex risk measures with the least penalty

On a probability space let `ρ` be a monotone, cash additive and convex function of the essentially
bounded losses. If `ρ` has the Fatou property, then

`ρ(X) = sup_Q (E_Q[X] - α(Q))`

over the probability measures `Q ≪ P`, where `α(Q) = sup_X (E_Q[X] - ρ(X))` is the least penalty
for which this holds. Conversely every function represented by some penalty is monotone, cash
additive, convex and has the Fatou property.

The acceptance set `{ρ ≤ 0}` is convex, and by the Krein–Šmulian theorem the Fatou property makes
it weak-star closed. A loss of risk above `b` leaves the acceptance set after the payment of `b`, so
an integrable weight separates it from that set. Monotonicity makes the weight nonnegative, and
strict separation gives it positive mass, so it is the density of a probability after normalisation.
Cash additivity turns the separation into a bound of its penalty.

**Values of the penalty.** A penalty is a function of measures with values in the extended reals.
The value `∞` excludes a measure from the supremum. Negative values are needed, because the theorem
does not assume `ρ(0) = 0` and the least penalty is only bounded below by `-ρ(0)`. At a probability
measure `Q ≪ P` the value `-∞` never occurs in a representation of a real-valued `ρ`
(`IsRepresentedByPenalty.ne_bot`), so a difference `∞ - ∞` does not arise.
`IsRepresentedByPenalty.isLUB_toReal` is the form with real penalties over the measures of finite
penalty. The value of a penalty at a measure that is not an absolutely continuous probability plays
no role.

Losses are signed as losses. For a monetary risk measure `φ` of gains put `ρ(X) = φ(-X)`; then
continuity from above of `φ` is continuity of `ρ` along increasing losses, see
`tfae_hasFatouProperty_of_convex` for this and other conditions equivalent to the Fatou property.
Coherent risk measures are the case where the penalty takes only the values `0` and `∞`
(`IsCoherentOnBoundedLosses.leastPenalty_eq`), and the least penalty of the entropic risk measure is
the relative entropy divided by the risk aversion (`leastPenalty_entropicRisk`).

## Main definitions

* `HasFatouProperty` is lower semicontinuity along uniformly essentially bounded
  almost surely convergent sequences.
* `IsConvexOnBoundedLosses`: monotonicity, cash additivity and convexity of a functional on `L∞(P)`.
* `IsRepresentedByPenalty`: `ρ(X)` is the supremum of `E_Q[X] - α(Q)` over probabilities `Q ≪ P`.
* `leastPenalty`: `Q ↦ sup_X (E_Q[X] - ρ(X))`.

## Main results

* `weakStarClosure_sublevel_eq_of_fatou`: a convex sublevel set of a monotone function with the
  Fatou property is weak-star closed.
* `convexRisk_representation`: a convex risk measure with the Fatou property is represented by its
  least penalty.
* `IsRepresentedByPenalty.leastPenalty_le`: every penalty that represents `ρ` is at least the least
  penalty on the absolutely continuous probabilities.
* `IsConvexRiskMeasure.on_bounded_losses`: a convex risk measure on integrable losses restricts to
  one on bounded losses.
* `isConvexOnBoundedLosses_and_hasFatouProperty_iff`: the functions represented by some penalty are
  exactly the convex risk measures with the Fatou property.
* `leastPenalty_eq_iSup_acceptance`: the least penalty is the supremum of `E_Q[X]` over the
  acceptable losses.
* `isRepresentedByPenalty_ite_top_iff`: a penalty that is finite on a family of probabilities only
  represents the least upper bound of the penalised expectations over that family.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete
  Time*][FollmerSchied], Theorem 4.33
* [H. Föllmer and A. Schied, *Convex measures of risk and trading constraints*][FollmerSchied2002]
* [F. Delbaen, *Coherent Risk Measures on General Probability Spaces*][Delbaen2002]

## Tags

convex risk measure, penalty function, Fatou property, acceptance set, weak-star topology, dual
representation, MSC 46E30, MSC 91G70, JEL G32
-/

@[expose] public section

namespace MeasureTheory

open scoped ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A bounded random variable of norm at most `C` lies between the constants `-C` and `C`. -/
theorem Lp.mem_Icc_const_of_norm_le [IsFiniteMeasure P] {X : Lp ℝ ∞ P} {C : ℝ} (h : ‖X‖ ≤ C) :
    X ∈ Set.Icc (Lp.const ∞ P (-C)) (Lp.const ∞ P C) := by
  have hX : ∀ᵐ ω ∂P, |X ω| ≤ C := (Lp.ae_le_norm_top X).mono fun _ hω ↦ hω.trans h
  constructor <;> apply (Lp.coeFn_le _ _).mp
  · filter_upwards [hX, Lp.coeFn_const ∞ P (-C)] with ω hω hc
    rw [hc]
    exact (abs_le.mp hω).1
  · filter_upwards [hX, Lp.coeFn_const ∞ P C] with ω hω hc
    rw [hc]
    exact (abs_le.mp hω).2

/-- Adding a constant to a bounded random variable adds it to the expectation under an absolutely
continuous probability measure. -/
theorem Lp.integral_add_const [IsFiniteMeasure P] {Q : Measure Ω} [IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (X : Lp ℝ ∞ P) (m : ℝ) :
    ∫ ω, (X + Lp.const ∞ P m : Lp ℝ ∞ P) ω ∂Q = ∫ ω, X ω ∂Q + m := by
  have he : (X + Lp.const ∞ P m : Lp ℝ ∞ P) =ᵐ[Q] fun ω ↦ X ω + m :=
    hQP.ae_eq ((Lp.coeFn_add X _).trans ((Lp.coeFn_const ∞ P m).mono fun ω h ↦ by
      rw [Pi.add_apply, h, Function.const_apply]))
  rw [integral_congr_ae he,
    integral_add ((Lp.memLp X).integrable_of_ac_top hQP) (integrable_const m)]
  simp

end MeasureTheory

namespace MathFinLib

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ρ : Lp ℝ ∞ P → ℝ}
  {α : Measure Ω → EReal}

/-! ### The Fatou property and weak-star closed sublevel sets -/

/-- The **Fatou property** of a loss risk measure on `L∞(P)`: `ρ(Y) ≤ liminf ρ(X_n)` for every
uniformly essentially bounded sequence `X_n` converging to `Y` almost surely. The lower limit is
taken in `ℝ`. For a monotone `ρ` the values `ρ(X_n)` are bounded (`exists_mem_Icc_of_monotone`), so
it is the usual one. -/
def HasFatouProperty (ρ : Lp ℝ ∞ P → ℝ) : Prop :=
  ∀ (X : ℕ → Lp ℝ ∞ P) (Y : Lp ℝ ∞ P), (∃ C, ∀ n, ‖X n‖ ≤ C) →
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ X n ω) atTop (𝓝 (Y ω))) →
    ρ Y ≤ liminf (fun n ↦ ρ (X n)) atTop

/-- A monotone functional is bounded along a uniformly bounded sequence. -/
theorem exists_mem_Icc_of_monotone [IsFiniteMeasure P] (mono : Monotone ρ)
    {X : ℕ → Lp ℝ ∞ P} (hb : ∃ C, ∀ n, ‖X n‖ ≤ C) :
    ∃ a b : ℝ, ∀ n, ρ (X n) ∈ Icc a b := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨_, _, fun n ↦ ⟨mono (Lp.mem_Icc_const_of_norm_le (hC n)).1,
    mono (Lp.mem_Icc_const_of_norm_le (hC n)).2⟩⟩

/-- **The Fatou property closes the sublevel sets.** If `ρ` is monotone and has the Fatou property,
each of its sublevel sets that is convex is weak-star closed. -/
theorem weakStarClosure_sublevel_eq_of_fatou [IsProbabilityMeasure P] (mono : Monotone ρ)
    (fatou : HasFatouProperty ρ) {c : ℝ} (convex : Convex ℝ {X | ρ X ≤ c}) :
    Lp.weakStarClosure {X | ρ X ≤ c} = {X | ρ X ≤ c} := by
  refine (Lp.weakStarClosure_eq_iff_closedUnderBoundedConvergence convex).2 ?_
  rintro X Y hX ⟨C, hC⟩ hlim
  have hbounded : ∃ C, ∀ n, ‖X n‖ ≤ C := ⟨max C 0, fun n ↦ by
    simpa using Lp.norm_le_of_ae_bound (le_max_right C 0)
      ((hC n).mono fun _ h ↦ h.trans (le_max_left C 0))⟩
  obtain ⟨a, _, hab⟩ := exists_mem_Icc_of_monotone mono hbounded
  exact (fatou X Y hbounded hlim).trans
    (liminf_le_of_frequently_le (.of_forall hX) (isBoundedUnder_of ⟨a, fun n ↦ (hab n).1⟩))

/-- The axioms of a **convex risk measure** on the bounded losses `L∞(P)`, in the loss convention of
`IsConvexRiskMeasure`: monotonicity for the almost-sure order, cash additivity and convexity. The
value at zero is not normalised. -/
structure IsConvexOnBoundedLosses [IsFiniteMeasure P] (ρ : Lp ℝ ∞ P → ℝ) : Prop where
  mono : Monotone ρ
  add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m
  convexOn : ConvexOn ℝ univ ρ

/-- A convex risk measure on integrable losses depends only on the almost-sure class. -/
theorem IsConvexRiskMeasure.congr_ae {r : (Ω → ℝ) → ℝ} (hr : IsConvexRiskMeasure P r)
    {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : X =ᵐ[P] Y) : r X = r Y :=
  (hr.mono hX hY (hXY.mono fun _ h ↦ h.le)).antisymm
    (hr.mono hY hX (hXY.symm.mono fun _ h ↦ h.le))

/-- A convex risk measure on integrable losses restricts to one on bounded losses. -/
theorem IsConvexRiskMeasure.on_bounded_losses [IsFiniteMeasure P] {r : (Ω → ℝ) → ℝ}
    (hr : IsConvexRiskMeasure P r) : IsConvexOnBoundedLosses (fun X : Lp ℝ ∞ P ↦ r X) := by
  have hI (X : Lp ℝ ∞ P) : Integrable X P :=
    (Lp.memLp X).integrable_of_ac_top Measure.AbsolutelyContinuous.rfl
  refine ⟨fun X Y h ↦ hr.mono (hI X) (hI Y) ((Lp.coeFn_le X Y).mpr h), fun X m ↦ ?_,
    convex_univ, fun X _ Y _ a b ha hb hab ↦ ?_⟩
  · have he : (X + Lp.const ∞ P m : Lp ℝ ∞ P) =ᵐ[P] fun ω ↦ X ω + m := by
      filter_upwards [Lp.coeFn_add X (Lp.const ∞ P m), Lp.coeFn_const ∞ P m] with ω h h'
      rw [h, Pi.add_apply, h', Function.const_apply]
    exact (hr.congr_ae (hI _) ((hI X).add (integrable_const m)) he).trans (hr.add_const (hI X) m)
  · have he : (a • X + b • Y : Lp ℝ ∞ P) =ᵐ[P] a • (X : Ω → ℝ) + b • (Y : Ω → ℝ) :=
      (Lp.coeFn_add _ _).trans ((Lp.coeFn_smul a X).add (Lp.coeFn_smul b Y))
    exact (hr.congr_ae (hI _) (((hI X).smul a).add ((hI Y).smul b)) he).trans_le
      (hr.convexOn.2 (hI X) (hI Y) ha hb hab)

/-- The acceptance set of a convex risk measure with the Fatou property is weak-star closed. -/
theorem IsConvexOnBoundedLosses.weakStarClosure_acceptance_eq [IsProbabilityMeasure P]
    (hρ : IsConvexOnBoundedLosses ρ) (fatou : HasFatouProperty ρ) :
    Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} :=
  weakStarClosure_sublevel_eq_of_fatou hρ.mono fatou (by simpa using hρ.convexOn.convex_le 0)

/-! ### Penalties -/

/-- The **least penalty** of a risk measure `ρ` of bounded losses at a measure `Q`: the supremum of
`E_Q[X] - ρ(X)` over all bounded losses. It is meant for probability measures `Q ≪ P`, where
`E_Q[X]` is finite and does not depend on the representative of `X`. -/
noncomputable def leastPenalty (ρ : Lp ℝ ∞ P → ℝ) (Q : Measure Ω) : EReal :=
  ⨆ X : Lp ℝ ∞ P, ((∫ ω, X ω ∂Q - ρ X : ℝ) : EReal)

/-- The least penalty bounds the excess of every expected loss over the risk. -/
theorem integral_sub_le_leastPenalty (ρ : Lp ℝ ∞ P → ℝ) (Q : Measure Ω) (X : Lp ℝ ∞ P) :
    ((∫ ω, X ω ∂Q - ρ X : ℝ) : EReal) ≤ leastPenalty ρ Q :=
  le_iSup (fun X : Lp ℝ ∞ P ↦ ((∫ ω, X ω ∂Q - ρ X : ℝ) : EReal)) X

/-- The penalty `α` **represents** the risk measure `ρ`: for every bounded loss `X`, `ρ(X)` is the
supremum of `E_Q[X] - α(Q)` over the probability measures `Q ≪ P`. -/
def IsRepresentedByPenalty (ρ : Lp ℝ ∞ P → ℝ) (α : Measure Ω → EReal) : Prop :=
  ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ((∫ ω, X ω ∂Q : ℝ) : EReal) - α Q) ''
    {Q | IsProbabilityMeasure Q ∧ Q ≪ P}) (ρ X : EReal)

/-- **A penalty represents `ρ` exactly when it describes the sublevels of `ρ`**: the risk of `X` is
at most `c` if and only if `E_Q[X] - c ≤ α(Q)` for every probability measure `Q ≪ P`. -/
theorem isRepresentedByPenalty_iff : IsRepresentedByPenalty ρ α ↔
    ∀ (X : Lp ℝ ∞ P) (c : ℝ), ρ X ≤ c ↔ ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
      ((∫ ω, X ω ∂Q - c : ℝ) : EReal) ≤ α Q := by
  have key (X : Lp ℝ ∞ P) (c : ℝ) : (c : EReal) ∈ upperBounds
      ((fun Q : Measure Ω ↦ ((∫ ω, X ω ∂Q : ℝ) : EReal) - α Q) ''
        {Q | IsProbabilityMeasure Q ∧ Q ≪ P}) ↔ ∀ Q : Measure Ω, IsProbabilityMeasure Q →
          Q ≪ P → ((∫ ω, X ω ∂Q - c : ℝ) : EReal) ≤ α Q := by
    simp only [mem_upperBounds, forall_mem_image, mem_ofPred_eq, and_imp]
    refine forall₃_congr fun Q _ _ ↦ ?_
    rw [EReal.sub_le_iff_le_add (.inr (EReal.coe_ne_top c)) (.inr (EReal.coe_ne_bot c)),
      EReal.coe_sub, EReal.sub_le_iff_le_add (.inl (EReal.coe_ne_bot c))
        (.inl (EReal.coe_ne_top c)), add_comm]
  refine forall_congr' fun X ↦ ?_
  rw [isLUB_iff_le_iff]
  refine ⟨fun h c ↦ by rw [← key, ← h, EReal.coe_le_coe_iff], fun h b ↦ ?_⟩
  induction b with
  | coe c => rw [EReal.coe_le_coe_iff, h, key]
  | top => exact iff_of_true le_top fun _ _ ↦ le_top
  | bot =>
    refine iff_of_false (EReal.bot_lt_coe _).not_ge fun hb ↦ ?_
    have := (h (ρ X - 1)).2 ((key X _).1 fun x hx ↦ (hb hx).trans bot_le)
    linarith

/-- For the least penalty one half of `isRepresentedByPenalty_iff` always holds. -/
private theorem isRepresentedByPenalty_leastPenalty_of_forall
    (h : ∀ (X : Lp ℝ ∞ P) (c : ℝ), (∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P →
      ((∫ ω, X ω ∂Q - c : ℝ) : EReal) ≤ leastPenalty ρ Q) → ρ X ≤ c) :
    IsRepresentedByPenalty ρ (leastPenalty ρ) :=
  isRepresentedByPenalty_iff.2 fun X c ↦ ⟨fun hc Q _ _ ↦
    (EReal.coe_le_coe_iff.2 (sub_le_sub_left hc _)).trans (integral_sub_le_leastPenalty ρ Q X),
    h X c⟩

/-- Penalties that agree on the absolutely continuous probabilities represent the same risk
measures. -/
theorem IsRepresentedByPenalty.congr {β : Measure Ω → EReal} (h : IsRepresentedByPenalty ρ α)
    (hαβ : ∀ Q : Measure Ω, IsProbabilityMeasure Q → Q ≪ P → α Q = β Q) :
    IsRepresentedByPenalty ρ β := fun X ↦ by
  have := h X
  rwa [image_congr fun Q hQ ↦ by rw [hαβ Q hQ.1 hQ.2]] at this

namespace IsRepresentedByPenalty

/-- A penalty bounds the excess of every expected loss over the risk. -/
theorem integral_sub_le (h : IsRepresentedByPenalty ρ α) [hQ : IsProbabilityMeasure Q]
    (hQP : Q ≪ P) (X : Lp ℝ ∞ P) : ((∫ ω, X ω ∂Q - ρ X : ℝ) : EReal) ≤ α Q :=
  (isRepresentedByPenalty_iff.1 h X (ρ X)).1 le_rfl Q hQ hQP

/-- **Minimality.** Every penalty that represents `ρ` is at least the least penalty at each
probability measure `Q ≪ P`. -/
theorem leastPenalty_le (h : IsRepresentedByPenalty ρ α) [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    leastPenalty ρ Q ≤ α Q :=
  iSup_le (h.integral_sub_le hQP)

/-- A penalty that represents a real-valued risk measure is not `-∞` at any probability measure
`Q ≪ P`. -/
theorem ne_bot (h : IsRepresentedByPenalty ρ α) [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    α Q ≠ ⊥ :=
  ((EReal.bot_lt_coe _).trans_le (h.integral_sub_le hQP 0)).ne'

/-- The representation in real numbers: `ρ(X)` is the least upper bound of `E_Q[X] - α(Q)` over the
probability measures `Q ≪ P` of finite penalty. -/
theorem isLUB_toReal (h : IsRepresentedByPenalty ρ α) (X : Lp ℝ ∞ P) :
    IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q - (α Q).toReal) ''
      {Q | IsProbabilityMeasure Q ∧ Q ≪ P ∧ α Q ≠ ⊤}) (ρ X) := by
  refine isLUB_iff_le_iff.2 fun c ↦ (isRepresentedByPenalty_iff.1 h X c).trans ?_
  simp only [mem_upperBounds, forall_mem_image, mem_ofPred_eq, and_imp]
  refine forall₃_congr fun Q hQ hQP ↦ ?_
  have hbot := h.ne_bot hQP
  generalize α Q = a at hbot ⊢
  induction a with
  | bot => exact absurd rfl hbot
  | top => simp
  | coe a =>
    rw [EReal.coe_le_coe_iff, EReal.toReal_coe, forall_prop_of_true (EReal.coe_ne_top a)]
    constructor <;> intro h <;> linarith

/-- A risk measure represented by a penalty is monotone, cash additive and convex. -/
theorem isConvexOnBoundedLosses [IsFiniteMeasure P] (h : IsRepresentedByPenalty ρ α) :
    IsConvexOnBoundedLosses ρ := by
  have hi := isRepresentedByPenalty_iff.1 h
  refine ⟨fun X Y hXY ↦ (hi X _).2 fun Q hQ hQP ↦ ?_, fun X m ↦ eq_of_forall_ge_iff fun c ↦ ?_,
    convex_univ, fun X _ Y _ a b ha hb hab ↦ (hi _ _).2 fun Q hQ hQP ↦ ?_⟩
  · refine (EReal.coe_le_coe_iff.2 (sub_le_sub_right ?_ _)).trans (h.integral_sub_le hQP Y)
    exact integral_mono_ae ((Lp.memLp X).integrable_of_ac_top hQP)
      ((Lp.memLp Y).integrable_of_ac_top hQP) (hQP.ae_le ((Lp.coeFn_le X Y).mpr hXY))
  · rw [← le_sub_iff_add_le, hi, hi]
    refine forall₃_congr fun Q hQ hQP ↦ ?_
    rw [Lp.integral_add_const hQP]
    ring_nf
  · obtain ⟨z, -, -, hz⟩ := KrepsYan.exists_density hQP
    have hX := h.integral_sub_le hQP X
    have hY := h.integral_sub_le hQP Y
    rw [← hz, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hz, hz]
    simp only [smul_eq_mul]
    generalize α Q = p at hX hY ⊢
    induction p with
    | bot => exact absurd hX (EReal.bot_lt_coe _).not_ge
    | top => exact le_top
    | coe p =>
      rw [EReal.coe_le_coe_iff] at hX hY ⊢
      calc a * ∫ ω, X ω ∂Q + b * ∫ ω, Y ω ∂Q - (a * ρ X + b * ρ Y)
          = a * (∫ ω, X ω ∂Q - ρ X) + b * (∫ ω, Y ω ∂Q - ρ Y) := by ring
        _ ≤ a * p + b * p := add_le_add (mul_le_mul_of_nonneg_left hX ha)
            (mul_le_mul_of_nonneg_left hY hb)
        _ = p := by rw [← add_mul, hab, one_mul]

/-- A risk measure represented by a penalty has the Fatou property. Each penalised expectation
converges by dominated convergence and is bounded above by the risk along the sequence. -/
theorem hasFatouProperty (h : IsRepresentedByPenalty ρ α) : HasFatouProperty ρ := by
  rintro X Y ⟨C, hC⟩ hlim
  have hi := isRepresentedByPenalty_iff.1 h
  have hbound (Q : Measure Ω) (hQP : Q ≪ P) (n : ℕ) : ∀ᵐ ω ∂Q, ‖X n ω‖ ≤ C :=
    hQP.ae_le ((Lp.ae_le_norm_top (X n)).mono fun _ h ↦ h.trans (hC n))
  have hnorm (Q : Measure Ω) (hQ : IsProbabilityMeasure Q) (hQP : Q ≪ P) (n : ℕ) :
      |∫ ω, X n ω ∂Q| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (hbound Q hQP n)
  have hupper (n : ℕ) : ρ (X n) ≤ C + ρ 0 := by
    refine (hi _ _).2 fun Q hQ hQP ↦ le_trans ?_ (h.integral_sub_le hQP 0)
    rw [EReal.coe_le_coe_iff, integral_congr_ae (hQP.ae_eq (Lp.coeFn_zero ℝ ∞ P))]
    have := (abs_le.mp (hnorm Q hQ hQP n)).2
    simp only [Pi.zero_apply, integral_zero]
    linarith
  refine (hi _ _).2 fun Q hQ hQP ↦ ?_
  have hle := h.integral_sub_le hQP
  generalize α Q = a at hle ⊢
  induction a with
  | bot => exact absurd (hle 0) (EReal.bot_lt_coe _).not_ge
  | top => exact le_top
  | coe a =>
    simp only [EReal.coe_le_coe_iff] at hle ⊢
    have hconv : Tendsto (fun n ↦ ∫ ω, X n ω ∂Q - a) atTop (𝓝 (∫ ω, Y ω ∂Q - a)) :=
      (tendsto_integral_of_dominated_convergence (fun _ ↦ C)
        (fun n ↦ (Lp.stronglyMeasurable (X n)).aestronglyMeasurable) (integrable_const C)
        (hbound Q hQP) (hQP.ae_le hlim)).sub_const a
    have := hconv.liminf_eq.symm.trans_le (liminf_le_liminf
      (.of_forall fun n ↦ sub_le_comm.1 (hle (X n))) hconv.isBoundedUnder_ge
      (isCoboundedUnder_ge_of_le atTop hupper))
    linarith

end IsRepresentedByPenalty

/-- **The least penalty through the acceptance set.** For a cash additive `ρ` and a probability
measure `Q ≪ P`, the least penalty is the supremum of `E_Q[X]` over the losses with `ρ(X) ≤ 0`. -/
theorem leastPenalty_eq_iSup_acceptance [IsFiniteMeasure P]
    (add_const : ∀ (X : Lp ℝ ∞ P) (m : ℝ), ρ (X + Lp.const ∞ P m) = ρ X + m)
    [IsProbabilityMeasure Q] (hQP : Q ≪ P) :
    leastPenalty ρ Q = ⨆ X ∈ {X | ρ X ≤ 0}, ((∫ ω, X ω ∂Q : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun X ↦ ?_) (iSup₂_le fun X (hX : ρ X ≤ 0) ↦ ?_)
  · have hmem : X + Lp.const ∞ P (-ρ X) ∈ {X | ρ X ≤ 0} :=
      ((add_const X _).trans (add_neg_cancel _)).le
    refine le_of_eq_of_le ?_ (le_iSup₂ (f := fun (X : Lp ℝ ∞ P) (_ : X ∈ {X | ρ X ≤ 0}) ↦
      ((∫ ω, X ω ∂Q : ℝ) : EReal)) _ hmem)
    rw [Lp.integral_add_const hQP, sub_eq_add_neg]
  · refine le_trans ?_ (integral_sub_le_leastPenalty ρ Q X)
    rw [EReal.coe_le_coe_iff]
    linarith

/-- **Penalties on a family of scenarios.** For a family `S` of probability measures `Q ≪ P` with
real penalties `a(Q)`, the penalty that is `a` on `S` and `∞` elsewhere represents `ρ` exactly when
`ρ(X)` is the least upper bound of `E_Q[X] - a(Q)` over `S` for every bounded loss `X`. -/
theorem isRepresentedByPenalty_ite_top_iff {S : Set (Measure Ω)} [DecidablePred (· ∈ S)]
    (a : Measure Ω → ℝ) (hS : ∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) :
    IsRepresentedByPenalty ρ (fun Q ↦ if Q ∈ S then (a Q : EReal) else ⊤) ↔
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q - a Q) '' S) (ρ X) := by
  rw [isRepresentedByPenalty_iff]
  refine forall_congr' fun X ↦ Iff.trans (forall_congr' fun c ↦ iff_congr Iff.rfl ?_)
    isLUB_iff_le_iff.symm
  simp only [mem_upperBounds, forall_mem_image]
  refine ⟨fun h Q hQ ↦ ?_, fun h Q _ _ ↦ ?_⟩
  · have := h Q (hS Q hQ).1 (hS Q hQ).2
    rw [ite_eq_left hQ, EReal.coe_le_coe_iff] at this
    linarith
  · split_ifs with hQ
    · rw [EReal.coe_le_coe_iff]
      linarith [h hQ]
    · exact le_top

/-- **Penalties with the values `0` and `∞`.** For a family `S` of probability measures `Q ≪ P`, the
penalty that is `0` on `S` and `∞` elsewhere represents `ρ` exactly when `ρ(X)` is the least upper
bound of `E_Q[X]` over `S` for every bounded loss `X`. -/
theorem isRepresentedByPenalty_zero_top_iff {S : Set (Measure Ω)} [DecidablePred (· ∈ S)]
    (hS : ∀ Q ∈ S, IsProbabilityMeasure Q ∧ Q ≪ P) :
    IsRepresentedByPenalty ρ (fun Q ↦ if Q ∈ S then 0 else ⊤) ↔
      ∀ X : Lp ℝ ∞ P, IsLUB ((fun Q : Measure Ω ↦ ∫ ω, X ω ∂Q) '' S) (ρ X) := by
  simpa using isRepresentedByPenalty_ite_top_iff (ρ := ρ) (fun _ ↦ 0) hS

/-! ### The representation -/

variable [IsProbabilityMeasure P]

/-- **Separation from the acceptance set.** Let `ρ` be a convex risk measure whose acceptance set
is weak-star closed. For every `b < ρ(X)` there are a probability density `z` and a real number `c`
such that `E[z Y] ≤ ρ(Y) + c` for all bounded losses `Y`, while `b + c < E[z X]`. -/
theorem IsConvexOnBoundedLosses.exists_density_of_lt (hρ : IsConvexOnBoundedLosses ρ)
    (closed : Lp.weakStarClosure {Y | ρ Y ≤ 0} = {Y | ρ Y ≤ 0})
    (X : Lp ℝ ∞ P) {b : ℝ} (hb : b < ρ X) :
    ∃ z : Lp ℝ 1 P, 0 ≤ z ∧ (∫ ω, z ω ∂P) = 1 ∧ ∃ c : ℝ,
      (∀ Y, Lp.integralPairing P Y z ≤ ρ Y + c) ∧ b + c < Lp.integralPairing P X z := by
  let A := {Y | ρ Y ≤ 0}
  have hA (Y : Lp ℝ ∞ P) : Y + Lp.const ∞ P (-ρ Y) ∈ A :=
    ((hρ.add_const Y _).trans (add_neg_cancel _)).le
  have hX : X + Lp.const ∞ P (-b) ∉ Lp.weakStarClosure A := by
    rw [show Lp.weakStarClosure A = A from closed]
    change ¬ ρ (X + Lp.const ∞ P (-b)) ≤ 0
    rw [hρ.add_const, ← sub_eq_add_neg]
    exact (sub_pos.mpr hb).not_ge
  obtain ⟨z, a, hz, ha⟩ := WeakBilin.exists_lt_of_notMem_closure (Lp.integralPairing P)
    (by simpa using hρ.convexOn.convex_le 0 : Convex ℝ A) hX
  -- an acceptable loss stays acceptable after subtracting a multiple of an event indicator
  have hz_nonneg : 0 ≤ z := by
    refine (KrepsYan.nonneg_iff_pair_indicator z).2 fun B hB ↦ ?_
    set e := indicatorConstLp ∞ hB (measure_ne_top P B) (1 : ℝ)
    set Y := (0 : Lp ℝ ∞ P) + Lp.const ∞ P (-ρ 0)
    by_contra! hneg
    let t := |a - Lp.integralPairing P Y z| / -Lp.integralPairing P e z
    have ht : 0 ≤ t := div_nonneg (abs_nonneg _) (neg_nonneg.2 hneg.le)
    have hmem : Y - t • e ∈ A := (hρ.mono (sub_le_self Y (by
      simpa using KrepsYan.smul_mono (KrepsYan.indicator_nonneg B hB) ht))).trans (hA 0)
    have h := hz _ hmem
    have hte : t * Lp.integralPairing P e z = -|a - Lp.integralPairing P Y z| := by
      unfold t
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hneg.ne]
    rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hte] at h
    linarith [le_abs_self (a - Lp.integralPairing P Y z)]
  have hne : z ≠ 0 := by
    rintro rfl
    have := (hz _ (hA 0)).trans ha
    simp at this
  obtain ⟨k, hk, hw, hw_mass⟩ := KrepsYan.exists_smul_integral_eq_one hz_nonneg hne
  have hshift (Y : Lp ℝ ∞ P) (r : ℝ) :
      Lp.integralPairing P (Y + Lp.const ∞ P (-r)) (k • z) =
        Lp.integralPairing P Y (k • z) - r := by
    rw [map_add, LinearMap.add_apply, Lp.integralPairing_const, hw_mass, mul_one, sub_eq_add_neg]
  have hpair (Y : Lp ℝ ∞ P) :
      Lp.integralPairing P Y (k • z) = k * Lp.integralPairing P Y z := by
    rw [map_smul, smul_eq_mul]
  refine ⟨k • z, hw, hw_mass, k * a, fun Y ↦ ?_, ?_⟩
  · rw [← sub_le_iff_le_add', ← hshift, hpair]
    exact mul_le_mul_of_nonneg_left (hz _ (hA Y)).le hk.le
  · rw [← lt_sub_iff_add_lt', ← hshift, hpair]
    exact mul_lt_mul_of_pos_left ha hk

/-- A convex risk measure whose acceptance set is weak-star closed is represented by its least
penalty. -/
theorem IsConvexOnBoundedLosses.isRepresentedByPenalty_of_weakStarClosure_eq
    (hρ : IsConvexOnBoundedLosses ρ)
    (closed : Lp.weakStarClosure {Y | ρ Y ≤ 0} = {Y | ρ Y ≤ 0}) :
    IsRepresentedByPenalty ρ (leastPenalty ρ) := by
  refine isRepresentedByPenalty_leastPenalty_of_forall fun X c h ↦ ?_
  by_contra! hlt
  obtain ⟨z, hz, hmass, p, hp, hX⟩ := hρ.exists_density_of_lt closed X hlt
  have hle := h _ (KrepsYan.isProbabilityMeasure_withDensity hz hmass)
    (withDensity_absolutelyContinuous _ _)
  have hpen : leastPenalty ρ (P.withDensity fun ω ↦ ENNReal.ofReal (z ω)) ≤ p :=
    iSup_le fun Y ↦ by
      rw [KrepsYan.integral_withDensity_eq_pairing hz, EReal.coe_le_coe_iff]
      exact sub_le_iff_le_add'.2 (hp Y)
  rw [KrepsYan.integral_withDensity_eq_pairing hz] at hle
  have := EReal.coe_le_coe_iff.1 (hle.trans hpen)
  linarith

/-- For convex risk measures the Fatou property is equivalent to weak-star closedness of the
acceptance set. The full list of equivalent conditions is `tfae_hasFatouProperty_of_convex`. -/
theorem IsConvexOnBoundedLosses.hasFatouProperty_iff_weakStarClosure_acceptance_eq
    (hρ : IsConvexOnBoundedLosses ρ) :
    HasFatouProperty ρ ↔ Lp.weakStarClosure {X | ρ X ≤ 0} = {X | ρ X ≤ 0} :=
  ⟨hρ.weakStarClosure_acceptance_eq, fun closed ↦
    (hρ.isRepresentedByPenalty_of_weakStarClosure_eq closed).hasFatouProperty⟩

/-- **Representation of convex risk measures** (Föllmer and Schied, Theorem 4.33, for losses). Let
`ρ` be a monotone, cash additive and convex function of the essentially bounded losses of a
probability space. If `ρ` has the Fatou property, then `ρ(X)` is the supremum of `E_Q[X] - α(Q)`
over the probability measures `Q ≪ P`, with the penalty `α(Q) = sup_X (E_Q[X] - ρ(X))`. This is the
least penalty that represents `ρ` (`IsRepresentedByPenalty.leastPenalty_le`). -/
theorem convexRisk_representation (hρ : IsConvexOnBoundedLosses ρ) (fatou : HasFatouProperty ρ) :
    IsRepresentedByPenalty ρ (leastPenalty ρ) :=
  hρ.isRepresentedByPenalty_of_weakStarClosure_eq (hρ.weakStarClosure_acceptance_eq fatou)

/-- **The risk measures represented by a penalty.** A real-valued function of the essentially
bounded losses is represented by some penalty exactly when it is monotone, cash additive, convex
and has the Fatou property. -/
theorem isConvexOnBoundedLosses_and_hasFatouProperty_iff :
    IsConvexOnBoundedLosses ρ ∧ HasFatouProperty ρ ↔ ∃ α, IsRepresentedByPenalty ρ α :=
  ⟨fun h ↦ ⟨_, convexRisk_representation h.1 h.2⟩,
    fun ⟨_, h⟩ ↦ ⟨h.isConvexOnBoundedLosses, h.hasFatouProperty⟩⟩

end MathFinLib
