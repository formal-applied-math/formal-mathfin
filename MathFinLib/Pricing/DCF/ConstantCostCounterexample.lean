/-
Copyright (c) 2026 Andreas Löffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andreas Löffler
-/
module

public import MathFinLib.Pricing.DCF.Transversality
public import MathFinLib.Probability.Discrete.FiniteProductPaths
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic

/-!
# Constant-cost counterexample to subjective transversality

Set the risk-free rate to zero and initial value to one. In period n, independently
of history, the three outcomes A, B, D have probabilities (p, p², 1-p-p²) under P
and (p², p, 1-p-p²) under Q. Here p = 2 a/(15+a), a = (1/2)^n.
The relative next value is u on A and d otherwise, and the relative cash flow
is 1/(2p) on B and zero otherwise.

Both laws concentrate on the countable set of paths with finitely many A or B
outcomes: the exceptional probabilities are summable. The two laws have the same
null singletons on this countable set, since their tails agree and every finite-prefix
factor is positive. Consequently they are equivalent on the entire product sigma algebra.

The conditional moments are obtained by multiplying the certified relative moments
below by the current value. Independence and the tower property give the residual
recursions. The Q residual tends to zero at every valuation date; the P residual
at date zero tends to 15/16, although the gross cost of capital is exactly 2.

The path model below constructs both laws and proves the measure equivalence,
conditional recursions, Q transversality, and the nonzero P residual limit.
## Main definitions

* `p`, `x`, `d`, `u`, and `c` specify the time-dependent relative outcomes.
* `law`, `firm`, and `cash` construct the two product
  laws, firm value, and payments.

## Main results

* `globally_equivalent` proves equivalence on the whole path space.
* `pricing_step` and `riskNeutral_transversal` establish the
  pricing recursions and risk-neutral transversality.
* `subjective_residual_limit` and `subjective_infinite_DCF`
  give the nonzero subjective residual and the discounted-payment limit.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoeffler2027]

## Tags

discounted cash flow, conditional expectation, firm valuation, MSC 91G50, JEL G32
-/

@[expose] public section

open Filter
open scoped Topology

namespace MathFinLib.DCF.ConstantCostCounterexample

/-- The positive time-dependent parameter controlling the exceptional-state probabilities. -/
noncomputable def p (n : ℕ) : ℝ := 2 * (1/2 : ℝ)^n / (15 + (1/2 : ℝ)^n)
/-- The auxiliary relative-moment coefficient used to define the value multipliers. -/
noncomputable def x (z : ℝ) : ℝ := (3-z)/(2*(1-z))
/-- The relative next firm value outside state A. -/
noncomputable def d (z : ℝ) : ℝ := 1/2-z*x z
/-- The relative next firm value in state A. -/
noncomputable def u (z : ℝ) : ℝ := d z+x z/z
/-- The relative cash payment in state B. -/
noncomputable def c (z : ℝ) : ℝ := 1/(2*z)

/-- The two subjective and the two pricing-measure relative moments. -/
theorem transition_moments (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/8) :
    z * u z + (1-z)*d z = 2-z/2 ∧
    z^2 * c z = z/2 ∧
    z^2 * u z + (1-z^2)*d z = 1/2 ∧
    z * c z = 1/2 := by
  have hn : 1-z ≠ 0 := by linarith
  have hz0 : z ≠ 0 := ne_of_gt hz
  constructor
  · unfold u d x
    field_simp [hz0, hn] <;> ring
  constructor
  · unfold c
    field_simp [hz0] <;> ring
  constructor
  · unfold u d x
    field_simp [hz0, hn] <;> ring
  · unfold c
    field_simp [hz0] <;> ring

/-- All three state probabilities and both value multipliers are positive. -/
theorem transition_positive (z : ℝ) (hz : 0 < z) (hz' : z ≤ 1/8) :
    0 < 1-z-z^2 ∧ 0 < d z ∧ 0 < u z ∧ 0 < c z := by
  have hn : 0 < 1-z := by linarith
  have hzsq : z^2 ≤ z := by nlinarith [mul_nonneg hz.le hn.le]
  have hx : 0 < x z := by
    unfold x
    exact div_pos (by linarith) (by positivity)
  have hd : 0 < d z := by
    unfold d x
    rw [sub_pos]
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < 2*(1-z))]
    nlinarith [sq_nonneg z]
  exact ⟨by linarith, hd, by unfold u; positivity, by unfold c; positivity⟩

/-- The deterministic subjective residual sequence, converging to 15/16. -/
noncomputable def residualP (n : ℕ) : ℝ := (15+(1/2 : ℝ)^n)/16
/-- The deterministic risk-neutral residual sequence, converging to zero. -/
noncomputable def residualQ (n : ℕ) : ℝ := (1/2 : ℝ)^n
/-- One minus the subjective residual, identified below with discounted payment sums. -/
noncomputable def partialP (n : ℕ) : ℝ := 1-residualP n
/-- One minus the risk-neutral residual. -/
noncomputable def partialQ (n : ℕ) : ℝ := 1-residualQ n

theorem p_bounds (n : ℕ) : 0 < p n ∧ p n ≤ 1/8 := by
  have ha : (1/2 : ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor
  · unfold p; positivity
  · unfold p
    rw [div_le_iff₀ (by positivity)]
    linarith

theorem residualP_zero : residualP 0 = 1 := by norm_num [residualP]
theorem residualQ_zero : residualQ 0 = 1 := by norm_num [residualQ]

/-- The factor 1-p/4 is the subjective value growth divided by gross cost 2. -/
theorem residualP_step (n : ℕ) :
    residualP (n+1) = residualP n * (1-p n/4) := by
  unfold residualP p
  rw [pow_succ]
  have h : (15 : ℝ)+(1/2 : ℝ)^n ≠ 0 := by positivity
  field_simp [h] <;> ring

theorem residualQ_step (n : ℕ) :
    residualQ (n+1) = residualQ n * (1/2) := by
  simp [residualQ, pow_succ]

/-- Chronological subjective cash-flow sums have the correct discounted increments. -/
theorem partialP_step (n : ℕ) :
    partialP (n+1) = partialP n + residualP n * (p n/4) := by
  unfold partialP
  rw [residualP_step]
  ring

theorem partialQ_step (n : ℕ) :
    partialQ (n+1) = partialQ n + residualQ n / 2 := by
  unfold partialQ
  rw [residualQ_step]
  ring

theorem residualQ_limit : Tendsto residualQ atTop (𝓝 0) := by
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem residualP_limit : Tendsto residualP atTop (𝓝 (15/16)) := by
  have h : Tendsto (fun n => (15 + residualQ n)/16) atTop (𝓝 ((15 + 0)/16)) :=
    (tendsto_const_nhds.add residualQ_limit).div_const (16 : ℝ)
  change Tendsto (fun n => (15 + (1/2 : ℝ)^n)/16) atTop (𝓝 (15/16))
  change Tendsto (fun n => (15 + (1/2 : ℝ)^n)/16) atTop (𝓝 ((15 + 0)/16)) at h
  norm_num at h ⊢
  exact h

theorem partialP_limit : Tendsto partialP atTop (𝓝 (1/16)) := by
  have h : Tendsto (fun n => (1 : ℝ)-residualP n) atTop (𝓝 (1-15/16)) :=
    tendsto_const_nhds.sub residualP_limit
  change Tendsto (fun n => 1 - residualP n) atTop (𝓝 (1/16))
  norm_num at h ⊢
  exact h

theorem partialQ_limit : Tendsto partialQ atTop (𝓝 1) := by
  change Tendsto (fun n => 1 - residualQ n) atTop (𝓝 1)
  simpa only [sub_zero] using (tendsto_const_nhds.sub residualQ_limit :
    Tendsto (fun n => (1 : ℝ)-residualQ n) atTop (𝓝 (1-0)))


section PathModel

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

/-- State 0 is A, state 1 is B, and state 2 is D. -/
abbrev State := Fin 3
/-- Infinite sequences of the three counterexample states. -/
abbrev Path := ℕ → State

/-- State probabilities at date `n`; `true` selects Q and `false` selects P. -/
noncomputable def weight (riskNeutral : Bool) (n : ℕ) (b : State) : ℝ :=
  if b = 0 then (if riskNeutral then p n ^ 2 else p n)
  else if b = 1 then (if riskNeutral then p n else p n ^ 2)
  else 1 - p n - p n ^ 2

theorem weight_pos (q : Bool) (n : ℕ) (b : State) : 0 < weight q n b := by
  have hp := p_bounds n
  have hd := (transition_positive (p n) hp.1 hp.2).1
  fin_cases b <;> cases q <;> simp [weight, hp.1, hd, pow_pos hp.1]

theorem weight_sum (q : Bool) (n : ℕ) : ∑ b : State, weight q n b = 1 := by
  cases q <;> simp [Fin.sum_univ_three, weight] <;> ring

/-- The probability measure at one date with the specified state weights. -/
noncomputable def coordinateLaw (q : Bool) (n : ℕ) : Measure State :=
  (PMF.ofFintype (fun b => ENNReal.ofReal (weight q n b)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => (weight_pos q n b).le), weight_sum]
    simp)).toMeasure

instance (q : Bool) (n : ℕ) : IsProbabilityMeasure (coordinateLaw q n) := by
  unfold coordinateLaw
  infer_instance

theorem coordinateLaw_singleton (q : Bool) (n : ℕ) (b : State) :
    coordinateLaw q n {b} = ENNReal.ofReal (weight q n b) := by
  simp [coordinateLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]

/-- The independent product law with date-dependent coordinate distributions. -/
noncomputable def law (q : Bool) : Measure Path := Measure.infinitePi (coordinateLaw q)
instance (q : Bool) : IsProbabilityMeasure (law q) := by unfold law; infer_instance

/-- The relative next firm value attached to the date and state. -/
noncomputable def multiplier (n : ℕ) (b : State) : ℝ :=
  if b = 0 then u (p n) else d (p n)

/-- Ex-dividend firm value, initialized at one. -/
noncomputable def firm : ℕ → Path → ℝ
  | 0, _ => 1
  | n+1, ω => firm n ω * multiplier n (ω n)

/-- Cash is paid only in state B. -/
noncomputable def cash : ℕ → Path → ℝ
  | 0, _ => 0
  | n+1, ω => firm n ω * (if ω n = 1 then c (p n) else 0)

theorem firm_adapted (n : ℕ) : PathAdaptedAt n (firm n) := by
  induction n with
  | zero => intro ω ω' h; rfl
  | succ n ih =>
    intro ω ω' h
    simp only [firm]
    rw [ih ω ω' (fun i hi => h i (by omega)), h n (by omega)]

theorem cash_adapted (n : ℕ) : PathAdaptedAt n (cash n) := by
  cases n with
  | zero => intro ω ω' h; rfl
  | succ n =>
    intro ω ω' h
    simp only [cash]
    rw [firm_adapted n ω ω' (fun i hi => h i (by omega)), h n (by omega)]

theorem firm_pos (n : ℕ) (ω : Path) : 0 < firm n ω := by
  induction n with
  | zero => norm_num [firm]
  | succ n ih =>
    have h := transition_positive (p n) (p_bounds n).1 (p_bounds n).2
    exact mul_pos ih (by unfold multiplier; split_ifs; exact h.2.2.1; exact h.2.1)

theorem cash_nonneg (n : ℕ) (ω : Path) : 0 ≤ cash n ω := by
  cases n with
  | zero => simp [cash]
  | succ n =>
    have h := transition_positive (p n) (p_bounds n).1 (p_bounds n).2
    simp only [cash]
    exact mul_nonneg (firm_pos n ω).le (by split_ifs; exact h.2.2.2.le; exact le_rfl)

private theorem law_mass_real (q : Bool) (n : ℕ) (b : State) :
    (coordinateLaw q n).real {b} = weight q n b := by
  rw [measureReal_def, coordinateLaw_singleton, ENNReal.toReal_ofReal (weight_pos q n b).le]

theorem firm_cond (q : Bool) (n : ℕ) :
    (law q)[firm (n+1) | flipFiltration n] =ᵐ[law q]
      fun ω => (if q then 1/2 else 2-p n/2) * firm n ω := by
  have h := condExp_infinitePi_varying_flipFiltration_succ (coordinateLaw q) (firm_adapted (n+1))
  refine h.trans (ae_of_all _ fun ω => ?_)
  have hf (b : State) : firm n (Function.update ω n b) = firm n ω :=
    firm_adapted n _ _ (fun i hi => Function.update_of_ne (by omega) _ _)
  have hm := transition_moments (p n) (p_bounds n).1 (p_bounds n).2
  simp only [firm, hf, Function.update_self, law_mass_real, multiplier, Fin.sum_univ_three]
  cases q <;> simp [weight] <;> nlinarith [congrArg (fun a : ℝ => a * firm n ω) hm.1,
    congrArg (fun a : ℝ => a * firm n ω) hm.2.2.1]

theorem cash_cond (q : Bool) (n : ℕ) :
    (law q)[cash (n+1) | flipFiltration n] =ᵐ[law q]
      fun ω => (if q then 1/2 else p n/2) * firm n ω := by
  have h := condExp_infinitePi_varying_flipFiltration_succ (coordinateLaw q) (cash_adapted (n+1))
  refine h.trans (ae_of_all _ fun ω => ?_)
  have hf (b : State) : firm n (Function.update ω n b) = firm n ω :=
    firm_adapted n _ _ (fun i hi => Function.update_of_ne (by omega) _ _)
  have hm := transition_moments (p n) (p_bounds n).1 (p_bounds n).2
  simp only [cash, hf, Function.update_self, law_mass_real, Fin.sum_univ_three]
  cases q <;> simp [weight] <;> nlinarith [congrArg (fun a : ℝ => a * firm n ω) hm.2.1,
    congrArg (fun a : ℝ => a * firm n ω) hm.2.2.2]

/-- Both one-period pricing equations, with constant gross rates 1 and 2. -/
theorem pricing_step (q : Bool) (n : ℕ) :
    (law q)[cash (n+1) + firm (n+1) | flipFiltration n] =ᵐ[law q]
      fun ω => (if q then 1 else 2) * firm n ω := by
  have h := condExp_add ((cash_adapted (n+1)).integrable (law q))
    ((firm_adapted (n+1)).integrable (law q)) (flipFiltration n)
  filter_upwards [h, firm_cond q n, cash_cond q n] with ω h hf hc
  change _ = _ at h
  rw [h]
  simp only [Pi.add_apply, hf, hc]
  cases q <;> simp <;> ring

/-- The expected continuation under Q at every fixed date. -/
theorem riskNeutral_continuation (t n : ℕ) :
    (law true)[firm (t+n) | flipFiltration t] =ᵐ[law true]
      fun ω => residualQ n * firm t ω := by
  induction n with
  | zero =>
    simp only [Nat.add_zero, residualQ_zero, one_mul]
    rw [condExp_of_stronglyMeasurable (flipFiltration.le t)
      (stronglyMeasurable_flipFiltration_iff.2 (firm_adapted t))
      ((firm_adapted t).integrable (law true))]
  | succ n ih =>
    have hstep : (law true)[firm (t+n+1) | flipFiltration (t+n)] =ᵐ[law true]
        (1/2 : ℝ) • firm (t+n) := by
      exact firm_cond true (t+n)
    have h := condExp_congr_ae (m := flipFiltration t) hstep
    have htower := condExp_condExp_of_le (μ := law true) (f := firm (t+n+1))
      (flipFiltration.mono (Nat.le_add_right t n)) (flipFiltration.le (t+n))
    have hsmul := condExp_smul (1/2 : ℝ) (firm (t+n)) (flipFiltration t)
      (μ := law true)
    filter_upwards [h, htower, hsmul, ih] with ω h ht hs hi
    rw [Nat.add_succ, residualQ_step, ← ht, h]
    change _ = _
    rw [hs]
    simp only [Pi.smul_apply, smul_eq_mul, hi]
    ring

theorem riskNeutral_transversal :
    RiskNeutralTransversality (law true) flipFiltration (fun _ _ => 1) firm := by
  intro t
  have h : ∀ᵐ ω ∂law true, ∀ n : ℕ,
      ((law true)[firm (t+n) | flipFiltration t]) ω = residualQ n * firm t ω := by
    rw [ae_all_iff]
    exact riskNeutral_continuation t
  filter_upwards [h] with ω h
  have he : (fun n => ((law true)[(fun x => firm (t+n) x / 1) | flipFiltration t]) ω) =
      fun n => residualQ n * firm t ω := by
    funext n
    simpa only [div_one] using h n
  rw [he]
  simpa only [zero_mul] using residualQ_limit.mul tendsto_const_nhds


/-- With either law the exceptional states occur only finitely often. -/
theorem eventually_normal (q : Bool) : ∀ᵐ ω ∂law q, ∃ N : ℕ, ∀ n ≥ N, ω n = 2 := by
  let E : ℕ → Set Path := fun n => {ω | ω n ≠ 2}
  have hmass (n : ℕ) (b : State) :
      law q {ω | ω n = b} = ENNReal.ofReal (weight q n b) := by
    rw [← coordinateLaw_singleton]
    have hm := Measure.infinitePi_map_eval (coordinateLaw q) n
    rw [← hm, Measure.map_apply (measurable_pi_apply n) (measurableSet_singleton b)]
    rfl
  have hbound (n : ℕ) : law q (E n) ≤ (1/2 : ℝ≥0∞)^n := by
    have hes : E n = {ω | ω n = 0} ∪ {ω | ω n = 1} := by
      ext ω
      change (ω n ≠ 2) ↔ (ω n = 0 ∨ ω n = 1)
      have hb : ∀ b : State, (b ≠ 2) ↔ (b = 0 ∨ b = 1) := by decide
      exact hb (ω n)
    rw [hes]
    refine (measure_union_le _ _).trans ?_
    rw [hmass, hmass, ← ENNReal.ofReal_add (weight_pos q n 0).le (weight_pos q n 1).le]
    have hsum : weight q n 0 + weight q n 1 = p n + p n^2 := by
      cases q <;> simp [weight] <;> ring
    rw [hsum, ← show ENNReal.ofReal (1/2 : ℝ) = (1/2 : ℝ≥0∞) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2)]; norm_num,
      ← ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hp := p_bounds n
    have hpa : p n ≤ (1/2 : ℝ)^n / 2 := by
      unfold p
      rw [div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((1/2 : ℝ)^n), pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_nonneg hp.1.le (show 0 ≤ 1-p n by linarith [hp.2])]
  have hs : (∑' n, law q (E n)) ≠ ∞ :=
    ne_top_of_le_ne_top (tsum_geometric_lt_top.2 (by norm_num : (1/2 : ℝ≥0∞) < 1)).ne
      (ENNReal.tsum_le_tsum hbound)
  filter_upwards [ae_eventually_notMem hs] with ω hw
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hw
  exact ⟨N, fun n hn => by simpa [E] using hN n hn⟩

/-- The two full path laws have the same null singletons on the eventually-normal paths.
Finite products over the common tail agree; positive prefix factors give bounds
in both directions on the singleton masses. -/
theorem singleton_null_iff (ω : Path) (N : ℕ) (hN : ∀ n ≥ N, ω n = 2) :
    law false {ω} = 0 ↔ law true {ω} = 0 := by
  classical
  let f (q : Bool) (n : ℕ) : ℝ≥0∞ := coordinateLaw q n {ω n}
  have hm (q : Bool) (n : ℕ) : f q n ≤ 1 := prob_le_one
  have hn (q : Bool) (n : ℕ) : f q n ≠ 0 := by
    rw [show f q n = coordinateLaw q n {ω n} from rfl, coordinateLaw_singleton]
    exact (ENNReal.ofReal_pos.mpr (weight_pos q n (ω n))).ne'
  have hcompare (a b : Bool) :
      (∏ i ∈ Finset.range N, f a i) * law b {ω} ≤ law a {ω} := by
    simp only [law, Measure.infinitePi_singleton]
    change (∏ i ∈ Finset.range N, f a i) * (∏' i, f b i) ≤ ∏' i, f a i
    rw [ENNReal.tprod_eq_iInf_prod (hm a)]
    apply le_iInf
    intro T
    let U := T.filter (fun i => i < N)
    let W := T.filter (fun i => ¬ i < N)
    have hU : U ⊆ Finset.range N := by
      intro i hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
    have hpre : (∏ i ∈ Finset.range N, f a i) ≤ ∏ i ∈ U, f a i :=
      Finset.prod_le_prod_of_subset_of_le_one hU (fun i _ _ => hm a i)
    have hpost : (∏' i, f b i) ≤ ∏ i ∈ W, f b i := by
      rw [ENNReal.tprod_eq_iInf_prod (hm b)]
      exact iInf_le _ W
    have he : (∏ i ∈ W, f b i) = ∏ i ∈ W, f a i := by
      apply Finset.prod_congr rfl
      intro i hi
      have hn' : N ≤ i := Nat.le_of_not_gt (Finset.mem_filter.mp hi).2
      simp [f, coordinateLaw_singleton, hN i hn', weight]
    calc
      _ ≤ (∏ i ∈ U, f a i) * (∏ i ∈ W, f b i) := mul_le_mul' hpre hpost
      _ = (∏ i ∈ T, f a i) := by
        rw [he]
        exact Finset.prod_filter_mul_prod_filter_not T (fun i => i < N) (f a)
  have hp (a : Bool) : (∏ i ∈ Finset.range N, f a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hn a i
  constructor
  · intro h
    have hh := hcompare false true
    rw [h] at hh
    exact (mul_eq_zero.mp (le_zero_iff.mp hh)).resolve_left (hp false)
  · intro h
    have hh := hcompare true false
    rw [h] at hh
    exact (mul_eq_zero.mp (le_zero_iff.mp hh)).resolve_left (hp true)

/-- Globally equivalent laws, not merely equivalent on every finite prefix. -/
theorem globally_equivalent : IsEquivProbMeasure (law false) (law true) := by
  classical
  let L : Set Path := {ω | ∃ N : ℕ, ∀ n ≥ N, ω n = 2}
  have hcount : L.Countable := by
    let pad (N : ℕ) (v : Fin N → State) : Path :=
      fun n => if h : n < N then v ⟨n,h⟩ else 2
    refine (Set.countable_iUnion fun N : ℕ => Set.countable_range (pad N)).mono ?_
    intro ω hω
    obtain ⟨N,hN⟩ := hω
    refine Set.mem_iUnion.2 ⟨N, ⟨flips N ω, ?_⟩⟩
    funext n
    by_cases hn : n < N
    · simp [pad, hn, flips]
    · simp [pad, hn, hN n (Nat.le_of_not_gt hn)]
  have hab (a b : Bool) : law a ≪ law b := by
    refine Measure.AbsolutelyContinuous.mk fun A _ hA => ?_
    have hsingle (ω : Path) (hω : ω ∈ L ∩ A) : law a {ω} = 0 := by
      have hb : law b {ω} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hω.2) hA
      obtain ⟨N,hN⟩ := hω.1
      have he := singleton_null_iff ω N hN
      cases a <;> cases b
      · exact hb
      · exact he.mpr hb
      · exact he.mp hb
      · exact hb
    have hzero : law a (L ∩ A) = 0 := by
      have hs : L ∩ A = ⋃ ω ∈ L ∩ A, ({ω} : Set Path) := by ext ω; simp
      rw [hs]
      exact (measure_biUnion_null_iff (hcount.mono Set.inter_subset_left)).2 hsingle
    have hcompl : law a Lᶜ = 0 := by
      have h := ae_iff.1 (eventually_normal a)
      simpa [L, Set.compl_def] using h
    exact measure_mono_null (show A ⊆ (L ∩ A) ∪ Lᶜ by
      intro ω hω
      by_cases hl : ω ∈ L
      · exact Or.inl ⟨hl,hω⟩
      · exact Or.inr hl) (measure_union_null hzero hcompl)
  exact ⟨inferInstance, hab true false, hab false true⟩

/-- Unconditional expectations under P obey the explicit residual recursion. -/
theorem subjective_residual (n : ℕ) :
    (∫ ω, firm n ω ∂law false) / (2 : ℝ)^n = residualP n := by
  induction n with
  | zero => simp [firm, residualP_zero]
  | succ n ih =>
    have h := integral_congr_ae (firm_cond false n)
    rw [integral_condExp (flipFiltration.le n)] at h
    simp only [Bool.false_eq_true, if_false] at h
    rw [integral_const_mul] at h
    rw [h, pow_succ, residualP_step, ← ih]
    ring

/-- The nonzero subjective residual limit. -/
theorem subjective_residual_limit :
    Tendsto (fun n => (∫ ω, firm n ω ∂law false) / (2 : ℝ)^n) atTop (𝓝 (15/16)) := by
  have he : (fun n => (∫ ω, firm n ω ∂law false) / (2 : ℝ)^n) = residualP :=
    funext subjective_residual
  rw [he]
  exact residualP_limit

/-- Hence the subjective DCF residual does not vanish at date zero. -/
theorem subjective_residual_not_zero :
    ¬ Tendsto (fun n => (∫ ω, firm n ω ∂law false) / (2 : ℝ)^n) atTop (𝓝 0) := by
  intro h
  have he := tendsto_nhds_unique subjective_residual_limit h
  norm_num at he


/-- The expected discounted cash-flow increment under P. -/
theorem subjective_cash_increment (n : ℕ) :
    (∫ ω, cash (n+1) ω ∂law false) / (2 : ℝ)^(n+1) = residualP n * (p n/4) := by
  have h := integral_congr_ae (cash_cond false n)
  rw [integral_condExp (flipFiltration.le n)] at h
  simp only [Bool.false_eq_true, if_false] at h
  rw [integral_const_mul] at h
  rw [h, pow_succ, ← subjective_residual n]
  ring

/-- The chronological P-discounted cash-flow sum through period N. -/
theorem subjective_partial_sum (N : ℕ) :
    (∑ n ∈ Finset.range N, (∫ ω, cash (n+1) ω ∂law false) / (2 : ℝ)^(n+1)) =
      partialP N := by
  induction N with
  | zero => simp [partialP, residualP_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, subjective_cash_increment, partialP_step]

/-- The infinite subjective DCF gives 1/16, although the initial price is one. -/
theorem subjective_infinite_DCF :
    Tendsto (fun N => ∑ n ∈ Finset.range N,
      (∫ ω, cash (n+1) ω ∂law false) / (2 : ℝ)^(n+1)) atTop (𝓝 (1/16)) := by
  have he : (fun N => ∑ n ∈ Finset.range N,
      (∫ ω, cash (n+1) ω ∂law false) / (2 : ℝ)^(n+1)) = partialP :=
    funext subjective_partial_sum
  rw [he]
  exact partialP_limit

end PathModel

end MathFinLib.DCF.ConstantCostCounterexample
