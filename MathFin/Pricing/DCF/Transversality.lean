/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFin.Pricing.DCF.RiskNeutralValuation
public import MathFin.Pricing.DCF.DeflatedTransversality
public import MathFin.Probability.Martingales.EquivMeasure
public import MathFin.Probability.Martingales.ChangeOfMeasure
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Transversality and infinite-horizon DCF

Transversality is almost sure convergence to zero of the conditional expectation of the
deflated future firm value, at every fixed valuation date. It selects a unique firm value
for a given pricing measure and cash flows. Global equivalence transfers the same sequence
of conditional expectations between null sets, not between different expectation operators.
No growth assumption on cash flows is made.

The infinite sum is expressed as the limit of chronological partial sums, so absolute
summability is not silently required.

## Main definitions

* `PathwiseDeflatedValueVanishes` states pathwise decay, distinct from conditional
  transversality.

## Main results

* `riskNeutralTransversality_iff_ae_under_subjective` transfers null sets for
  the same conditional-expectation sequence.
* `subjective_transversality_of_bounded_density_nonnegative_risk_premium` gives
  sufficient conditions for subjective transversality.
* `infinite_valuation_iff_conditional_transversality` identifies the residual
  condition for convergence of chronological DCF sums.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]
## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace MathFin

variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}

/-- Global equivalence transfers almost sure convergence of the same sequence of random
variables. Equivalence of the restrictions to each finite date is not sufficient. -/
theorem ae_tendsto_iff_of_equiv (h : IsEquivProbMeasure P Q)
    (X : ℕ → Ω → ℝ) (L : Ω → ℝ) :
    (∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) ↔
      (∀ᵐ ω ∂Q, Tendsto (fun n => X n ω) atTop (𝓝 (L ω))) :=
  ⟨fun hp => h.ac.ae_le hp, fun hq => h.ac'.ae_le hq⟩

namespace DCF

/-- Compatibility name; the definition belongs to general pricing theory. -/
abbrev RiskNeutralTransversality := @MathFin.RiskNeutralTransversality

/-- Global equivalence changes only the null sets, not the conditional expectation law. -/
theorem riskNeutralTransversality_iff_ae_under_subjective
    (h : IsEquivProbMeasure P Q) (F : Filtration ℕ m) (B V : Process Ω) :
    RiskNeutralTransversality Q F B V ↔
      ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n =>
        (Q[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0) := by
  constructor
  · intro ht t
    exact h.ac'.ae_le (ht t)
  · intro ht t
    exact h.ac.ae_le (ht t)

/-- Almost sure convergence of the firm value divided by the money-market account.
The account is intended to be strictly positive; this definition imposes only the
limit, not integrability or convergence of expectations. -/
def PathwiseDeflatedValueVanishes (Q : Measure Ω) (B V : Process Ω) : Prop :=
  ∀ᵐ ω ∂Q, Tendsto (fun n => V n ω / B n ω) atTop (𝓝 0)

/-- The pathwise transversality condition is unchanged under global equivalence. -/
theorem pathwiseDeflatedValueVanishes_iff_of_equiv (h : IsEquivProbMeasure P Q)
    (B V : Process Ω) :
    PathwiseDeflatedValueVanishes P B V ↔ PathwiseDeflatedValueVanishes Q B V :=
  ae_tendsto_iff_of_equiv h (fun n ω => V n ω / B n ω) (fun _ => 0)

/-- A finite limiting ratio of the two discount denominators suffices for transferring
pathwise convergence to the subjective denominator. This is a separate hypothesis;
measure equivalence by itself does not control discount denominators. -/
theorem subjective_pathwise_of_riskNeutral
    (h : IsEquivProbMeasure P Q) {B K V : Process Ω} {L : Ω → ℝ}
    (htrans : PathwiseDeflatedValueVanishes Q B V)
    (hB : ∀ᵐ ω ∂P, ∀ n, B n ω ≠ 0)
    (hK : ∀ᵐ ω ∂P, ∀ n, K n ω ≠ 0)
    (hratio : ∀ᵐ ω ∂P, Tendsto (fun n => B n ω / K n ω) atTop (𝓝 (L ω))) :
    PathwiseDeflatedValueVanishes P K V := by
  have hp := (pathwiseDeflatedValueVanishes_iff_of_equiv h B V).mpr htrans
  unfold PathwiseDeflatedValueVanishes at hp ⊢
  filter_upwards [hp, hB, hK, hratio] with ω hv hb hk hr
  have heq : (fun n => V n ω / K n ω) =
      fun n => (V n ω / B n ω) * (B n ω / K n ω) := by
    funext n
    field_simp [hb n, hk n] <;> ring
  rw [heq]
  simpa only [zero_mul] using hv.mul hr

/-- At a fixed date, transversality of the conditional continuation value is equivalent
to convergence of the chronological partial sums to the current firm value, whenever
the finite-cutoff valuation identities hold. -/
theorem partialSums_tendsto_iff_continuation
    (M : Measure Ω) (S R : Process Ω) (v : Ω → ℝ)
    (hfinite : ∀ᵐ ω ∂M, ∀ n, v ω = S n ω + R n ω) :
    (∀ᵐ ω ∂M, Tendsto (fun n => S n ω) atTop (𝓝 (v ω))) ↔
      (∀ᵐ ω ∂M, Tendsto (fun n => R n ω) atTop (𝓝 0)) := by
  constructor
  · intro hs
    filter_upwards [hfinite, hs] with ω hf hl
    have heq : (fun n => R n ω) = fun n => v ω - S n ω := by
      funext n
      linarith [hf n]
    rw [heq]
    simpa only [sub_self] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => v ω) atTop (𝓝 (v ω))).sub hl
  · intro hr
    filter_upwards [hfinite, hr] with ω hf hl
    have heq : (fun n => S n ω) = fun n => v ω - R n ω := by
      funext n
      linarith [hf n]
    rw [heq]
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => v ω) atTop (𝓝 (v ω))).sub hl

section BoundedDensity

open scoped ENNReal

variable [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Bayes' formula in product form. The density is represented by a real
nonnegative function Z with P = Q.withDensity (ofReal Z). -/
private theorem density_condExp_product
    (F : Filtration ℕ m) (t : ℕ) {Z Y : Ω → ℝ}
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω) (hZi : Integrable Z Q)
    (hP : P = Q.withDensity (fun ω => ENNReal.ofReal (Z ω)))
    (hY : Integrable Y P) :
    Q[(fun ω => Z ω * Y ω) | F t] =ᵐ[Q]
      fun ω => (Q[Z | F t]) ω * (P[Y | F t]) ω := by
  have transport (f : Ω → ℝ) (hf : Integrable f P) :
      Integrable (fun ω => f ω * Z ω) Q := by
    rw [hP] at hf
    have hh := (integrable_withDensity_iff_integrable_smul₀'
      hZ.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hf
    have he : (fun ω => (ENNReal.ofReal (Z ω)).toReal • f ω) = (fun ω => f ω * Z ω) := by
      funext ω
      rw [ENNReal.toReal_ofReal (hZ0 ω), smul_eq_mul, mul_comm]
    exact he ▸ hh
  have hYi := transport Y hY
  have hCi := transport (P[Y | F t]) integrable_condExp
  have heq : Q[(fun ω => (P[Y | F t]) ω * Z ω) | F t] =ᵐ[Q]
      Q[(fun ω => Y ω * Z ω) | F t] := by
    have hset : ∀ A : Set Ω, MeasurableSet[F t] A →
        ∫ ω in A, (P[Y | F t]) ω * Z ω ∂Q =
          ∫ ω in A, Y ω * Z ω ∂Q := by
      intro A hA
      rw [← setIntegral_withDensity_ofReal hZ.aestronglyMeasurable hZ0 _ (F.le t A hA),
        ← setIntegral_withDensity_ofReal hZ.aestronglyMeasurable hZ0 _ (F.le t A hA),
        ← hP, setIntegral_condExp (F.le t) hY hA]
    apply ae_eq_condExp_of_forall_setIntegral_eq (F.le t) hYi
    · intro A _ _
      exact integrable_condExp.integrableOn
    · intro A hA _
      rw [setIntegral_condExp (F.le t) hCi hA, hset A hA]
    · exact stronglyMeasurable_condExp.aestronglyMeasurable
  have hp := condExp_mul_of_stronglyMeasurable_left
    (m := F t) (μ := Q) (f := P[Y | F t]) (g := Z)
    stronglyMeasurable_condExp hCi hZi
  have hh := heq.symm.trans hp
  have he : (fun ω => Y ω * Z ω) = (fun ω => Z ω * Y ω) :=
    funext fun ω => mul_comm _ _
  rw [he] at hh
  filter_upwards [hh] with ω hω
  exact hω.trans (mul_comm _ _)

/-- A strictly positive density has strictly positive conditional expectation. -/
private theorem density_condExp_pos (F : Filtration ℕ m) (t : ℕ)
    {Z : Ω → ℝ} (hZi : Integrable Z Q) (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω) :
    ∀ᵐ ω ∂Q, 0 < (Q[Z | F t]) ω := by
  let A : Set Ω := {ω | (Q[Z | F t]) ω = 0}
  have hA : MeasurableSet[F t] A :=
    stronglyMeasurable_condExp.measurable (measurableSet_singleton 0)
  have hAm : MeasurableSet A := F.le t A hA
  have hzero : ∫ ω in A, Z ω ∂Q = 0 := by
    rw [← setIntegral_condExp (F.le t) hZi hA]
    calc
      _ = ∫ _ω in A, (0 : ℝ) ∂Q := by
        apply integral_congr_ae
        exact (ae_restrict_mem hAm).mono fun ω hω => hω
      _ = 0 := by simp
  have hz : Z =ᵐ[Q.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_of_ae hZpos).mono fun _ hz => hz.le) hZi.integrableOn).mp hzero
  have hnot : ∀ᵐ ω ∂Q.restrict A, False :=
    (hz.and (ae_restrict_of_ae hZpos)).mono fun ω ⟨he, hp⟩ => (ne_of_gt hp he).elim
  have hnot' := (ae_restrict_iff' hAm).mp hnot
  filter_upwards [hnot', condExp_nonneg (hZpos.mono fun _ hz => hz.le)] with ω hn hp
  exact lt_of_le_of_ne hp (Ne.symm (fun he => hn he))

/-- If the subjective likelihood ratio is bounded and the risk premium is
nonnegative in every period, risk-neutral transversality implies the subjective
continuation limit. Both interest-rate processes may be stochastic. Positive
gross rates and nonnegative firm values are required; no cash-flow growth
assumption is needed. The real density Z represents dP/dQ. -/
theorem subjective_transversality_of_bounded_density_nonnegative_risk_premium
    (h : IsEquivProbMeasure P Q) (F : Filtration ℕ m)
    (r k V : Process Ω) {Z : Ω → ℝ} {M : ℝ}
    (hZ : Measurable Z) (hZ0 : ∀ ω, 0 ≤ Z ω)
    (hZi : Integrable Z Q) (hZpos : ∀ᵐ ω ∂Q, 0 < Z ω)
    (hP : P = Q.withDensity (fun ω => ENNReal.ofReal (Z ω)))
    (hM : 0 ≤ M) (hbound : ∀ᵐ ω ∂Q, Z ω ≤ M)
    (hr : ∀ᵐ ω ∂Q, ∀ i, 0 < 1 + r i ω)
    (hrisk : ∀ᵐ ω ∂Q, ∀ i, r i ω ≤ k i ω)
    (hV : ∀ᵐ ω ∂Q, ∀ i, 0 ≤ V i ω)
    (hIQ : ∀ i, Integrable (fun ω => V i ω / discountDenom (fun j => r j ω) 0 i) Q)
    (hIP : ∀ i, Integrable (fun ω => V i ω / discountDenom (fun j => k j ω) 0 i) P)
    (htv : RiskNeutralTransversality Q F
      (fun i ω => discountDenom (fun j => r j ω) 0 i) V) :
    ∀ t : ℕ, ∀ᵐ ω ∂P, Tendsto (fun n =>
      (P[(fun x => V (t+n) x / discountDenom (fun j => k j x) 0 (t+n)) | F t]) ω)
      atTop (𝓝 0) := by
  intro t
  let X : Process Ω := fun i ω => V i ω / discountDenom (fun j => r j ω) 0 i
  let Y : Process Ω := fun i ω => V i ω / discountDenom (fun j => k j ω) 0 i
  have hxy : ∀ᵐ ω ∂Q, ∀ i, 0 ≤ Y i ω ∧ Y i ω ≤ X i ω := by
    filter_upwards [hr, hrisk, hV] with ω hr hk hv
    have hb : ∀ i, 0 < discountDenom (fun j => r j ω) 0 i ∧
        discountDenom (fun j => r j ω) 0 i ≤ discountDenom (fun j => k j ω) 0 i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        rw [discountDenom_succ _ (Nat.zero_le i), discountDenom_succ _ (Nat.zero_le i)]
        exact ⟨mul_pos ih.1 (hr i), mul_le_mul ih.2 (by linarith [hk i])
          (hr i).le (ih.1.le.trans ih.2)⟩
    intro i
    exact ⟨div_nonneg (hv i) ((hb i).1.le.trans (hb i).2),
      div_le_div_of_nonneg_left (hv i) (hb i).1 (hb i).2⟩
  have hcompare (i : ℕ) : ∀ᵐ ω ∂Q,
      (Q[Z | F t]) ω * (P[Y i | F t]) ω ≤ M * (Q[X i | F t]) ω := by
    have hi : Integrable (fun ω => Z ω * Y i ω) Q := by
      have hh := hIP i
      change Integrable (Y i) P at hh
      rw [hP] at hh
      have hh' := (integrable_withDensity_iff_integrable_smul₀'
        hZ.aemeasurable.ennreal_ofReal
        (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hh
      have he : (fun ω => (ENNReal.ofReal (Z ω)).toReal • Y i ω) = (fun ω => Z ω * Y i ω) := by
        funext ω
        rw [ENNReal.toReal_ofReal (hZ0 ω), smul_eq_mul]
      exact he ▸ hh'
    have hle : (fun ω => Z ω * Y i ω) ≤ᵐ[Q] (M • X i) := by
      filter_upwards [hxy, hbound] with ω hxy hb
      exact mul_le_mul hb (hxy i).2 (hxy i).1 hM
    have hm := condExp_mono (m := F t) hi ((hIQ i).const_mul M) hle
    have hb := density_condExp_product F t hZ hZ0 hZi hP (hIP i)
    filter_upwards [hm, hb, condExp_smul M (X i) (F t)] with ω hm hb hs
    change (Q[(fun x => Z x * Y i x) | F t]) ω ≤
      (Q[M • X i | F t]) ω at hm
    change (Q[(fun x => Z x * Y i x) | F t]) ω =
      (Q[Z | F t]) ω * (P[Y i | F t]) ω at hb
    change (Q[M • X i | F t]) ω = M * (Q[X i | F t]) ω at hs
    calc
      _ = (Q[(fun x => Z x * Y i x) | F t]) ω := hb.symm
      _ ≤ (Q[M • X i | F t]) ω := hm
      _ = _ := hs
  have hnon (i : ℕ) : ∀ᵐ ω ∂Q, 0 ≤ (P[Y i | F t]) ω :=
    h.ac.ae_le (condExp_nonneg (h.ac'.ae_le (hxy.mono fun ω hx => (hx i).1)))
  have hcomp : ∀ᵐ ω ∂Q, ∀ n : ℕ,
      (Q[Z | F t]) ω * (P[Y (t+n) | F t]) ω ≤ M * (Q[X (t+n) | F t]) ω := by
    rw [ae_all_iff]
    exact fun n => hcompare (t+n)
  have hn : ∀ᵐ ω ∂Q, ∀ n : ℕ, 0 ≤ (P[Y (t+n) | F t]) ω := by
    rw [ae_all_iff]
    exact fun n => hnon (t+n)
  apply h.ac'.ae_le
  filter_upwards [htv t, density_condExp_pos F t hZi hZpos, hcomp, hn] with ω ht hz hc hn
  have ht' : Tendsto (fun n => (Q[X (t+n) | F t]) ω) atTop (𝓝 0) := ht
  have hb : Tendsto (fun n => (M / (Q[Z | F t]) ω) * (Q[X (t+n) | F t]) ω)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => M / (Q[Z | F t]) ω)
        atTop (𝓝 (M / (Q[Z | F t]) ω))).mul ht'
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb hn
  intro n
  have hh : (P[Y (t+n) | F t]) ω ≤ (M * (Q[X (t+n) | F t]) ω) / (Q[Z | F t]) ω :=
    (le_div_iff₀ hz).2 (by rw [mul_comm]; exact hc n)
  simpa only [div_mul_eq_mul_div] using hh

end BoundedDensity

section DeterministicRates

variable {M : Measure Ω} [IsProbabilityMeasure M]
  {F : Filtration ℕ m} {CF V : Process Ω} {k : ℕ → ℝ} {t : ℕ}

/-- Infinite-horizon valuation under any probability law with deterministic gross rates.
Cutoffs are indexed by `t + n`. The conditional continuation limit is necessary and
sufficient, given the one-period pricing equations. It does not follow from pathwise
transversality alone. -/
theorem infinite_valuation_iff_conditional_transversality
    (hCF : ∀ i, Integrable (CF (i + 1)) M)
    (hV : ∀ i, Integrable (V i) M)
    (hknown : Measurable[F t] (V t))
    (hgross : ∀ i, 1 + k i ≠ 0)
    (hstep : ∀ i, (1 + k i) • V i =ᵐ[M] M[CF (i + 1) + V (i + 1) | F i]) :
    (∀ᵐ ω ∂M, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (M[CF s | F t]) ω / discountDenom k t s) atTop (𝓝 (V t ω))) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[V (t + n) | F t]) ω / discountDenom k t (t + n)) atTop (𝓝 0)) := by
  apply partialSums_tendsto_iff_continuation
  rw [ae_all_iff]
  intro n
  exact valuationWithContinuation (T := t + n)
    (fun i _ => hCF i) (fun i _ => hV i) hknown
    (fun i _ => hgross i) (fun i _ => hstep i) (Nat.le_add_right t n) le_rfl

/-- An algebraic identity for deflated processes, dividing each payoff before taking
its conditional expectation. The pricing recursion is imposed on the deflated value
process; no deterministic-rate assumption is used. Interpreting `B` as a money-market
account additionally requires positivity, which this identity does not assume. -/
theorem infinite_deflated_valuation_iff_conditional_transversality
    {B : Process Ω}
    (hCF : ∀ i, Integrable (fun ω => CF (i + 1) ω / B (i + 1) ω) M)
    (hV : ∀ i, Integrable (fun ω => V i ω / B i ω) M)
    (hknown : Measurable[F t] (fun ω => V t ω / B t ω))
    (hstep : ∀ i, (fun ω => V i ω / B i ω) =ᵐ[M]
      M[(fun ω => CF (i + 1) ω / B (i + 1) ω) +
        (fun ω => V (i + 1) ω / B (i + 1) ω) | F i]) :
    (∀ᵐ ω ∂M, Tendsto (fun n => ∑ s ∈ Finset.Ioc t (t + n),
      (M[(fun x => CF s x / B s x) | F t]) ω) atTop (𝓝 (V t ω / B t ω))) ↔
    (∀ᵐ ω ∂M, Tendsto (fun n =>
      (M[(fun x => V (t + n) x / B (t + n) x) | F t]) ω) atTop (𝓝 0)) := by
  have h := infinite_valuation_iff_conditional_transversality
    (CF := fun i ω => CF i ω / B i ω) (V := fun i ω => V i ω / B i ω)
    (k := fun _ => 0) hCF hV hknown (by simp) (by simpa using hstep)
  simpa [discountDenom] using h

end DeterministicRates

end DCF
end MathFin
