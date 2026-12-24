/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib

/-!
# A payment that depends on an unlisted company, hedged with a listed share

A listed company and an unlisted one work on the same technology. At the time `1` there is news for
the industry, good or bad. The listed share, in units of the money market, is quoted at `s` before
the news and at `u` or `d` after it, with `d < s < u`. The state of the unlisted company is one of
finitely many and is known at the same time. It depends on the news, but the news does not determine
it.

A seller promises a payment `H` which depends on both, for example the value of an employee's
options on the unlisted company. The seller can trade the listed share in continuous time up to
`T ≥ 1`, and has the exponential utility with risk aversion `γ`. The law `P` of the scenarios is any
probability which gives each of them a positive mass.

**The answer** (`sellerPrice_eq`): the exponential indifference price is

`q c(good) + (1 - q) c(bad)`, with `q = (s - d) / (u - d)`,

where `c(b)` is the certainty equivalent `log E[exp (γ H) | b] / γ` of the payment given the news.
So the two risks are priced in different ways. The news is priced with the probability `q` which
the quote implies, and its probability under `P` plays no role. The state of the unlisted company
given the news is priced with the real probabilities and the risk aversion of the seller.

* **Small risk aversion**: the price tends to `q E[H | good] + (1 - q) E[H | bad]`. This is not the
  mean `E[H]`, unless `q` is the real probability of good news or the two conditional means agree.
* **Large risk aversion**: the price tends to the mean of the largest payment given the news. This
  is the least capital with which the seller, holding a fixed number of listed shares, can pay in
  every scenario (`isLeast_cover`).

**How the theorem is used.** The price is defined by two infima over the gains of all predictable
strategies in continuous time against a price which jumps. The duality with relative entropy
replaces each of them by a maximum over the pricing laws of finite entropy, and these are the
probabilities which give good news the mass `q`
(`mem_finiteEntropyPricingLaws_listed_iff`). The maximum is then a computation in a finite space.
The share jumps, so the theorem that the price tends to the superhedging price for continuous prices
does not apply. For a fixed number of shares `isLeast_cover` shows the same by hand.

**Limits.** The news comes at a known time and the share does not move before it. The share takes
only two values, so that the risk of the news can be hedged completely. The seller trades without
costs. The payment is made at `T` and is measured in units of the money market.

For one trading period and two states of the unlisted company this is the formula
`E_Q[log E_Q(exp (γ H) | news) / γ]` of Musiela and Zariphopoulou, in which `Q` is the pricing law
of least entropy: under it the news has the probability `q`, and the unlisted company has its real
law given the news.

## Main results

* `mem_finiteEntropyPricingLaws_listed_iff`: the pricing laws of the listed share.
* `sellerPrice_eq`: the price of the payment.
* `tendsto_sellerPrice_zero`, `tendsto_sellerPrice_atTop`: small and large risk aversion.
* `isLeast_cover`: the limit for large risk aversion is the cost of full cover.

## References

* [M. Musiela and T. Zariphopoulou, *A valuation algorithm for indifference prices in incomplete
  markets*][MusielaZariphopoulou2004], Propositions 2 and 7, for one period and two states
* [F. Delbaen, P. Grandits, T. Rheinländer, D. Samperi, M. Schweizer and C. Stricker, *Exponential
  hedging and entropic penalties*][DelbaenGranditsRheinlanderSamperiSchweizerStricker2002]

## Tags

exponential utility, indifference price, incomplete market, non-traded risk, relative entropy, jump,
certainty equivalent, JEL D81, JEL G13, MSC 91B16, MSC 91G20
-/

@[expose] public section

namespace MathFinLib.Examples.UnlistedClaim

open MeasureTheory ProbabilityTheory InformationTheory Filter Set MathFinLib
open scoped NNReal ENNReal Topology

variable {κ : Type*} [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
  (P : Measure (Bool × κ)) (u d s : ℝ) (H : Bool × κ → ℝ) (γ : ℝ)

/-- The **listed share**, in units of the money market: `s` before the announcement at the time `1`,
and from then on `u` if the news is good and `d` if it is bad. -/
noncomputable def listed : Market Unit (Bool × κ) :=
  Market.revealed P (D := fun ω ↦ if ω.1 then u else d) (θ := fun _ ↦ 1) .of_discrete .of_discrete
    s 0

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- The scenarios with the news `b`, good (`true`) or bad (`false`). -/
def news (b : Bool) : Set (Bool × κ) := Prod.fst ⁻¹' {b}

/-- The probability of the news implied by the quote: with it `s` is the mean of the later price. -/
noncomputable def quoted (b : Bool) : ℝ := if b then (s - d) / (u - d) else (u - s) / (u - d)

omit [Finite κ] [MeasurableSingletonClass κ] in
/-- The seller's **certainty equivalent** of the payment `H` once the news `b` is known: the
entropic risk of `H` under the real probabilities, given the news. -/
noncomputable def certain (b : Bool) : ℝ := entropicRisk H P[|news b] γ

/-- The logarithm of the density, relative to `P`, of the optimal pricing law of the claim. -/
private noncomputable def logDensity (ω : Bool × κ) : ℝ :=
  γ * (H ω - certain P H γ ω.1) + Real.log (quoted u d s ω.1 / P.real (news ω.1))

variable {P u d s H γ}

omit [Finite κ] [MeasurableSingletonClass κ] in
private theorem measurableSet_news (b : Bool) : MeasurableSet (news (κ := κ) b) :=
  measurable_fst (.singleton b)

private theorem integral_eq_add {Q : Measure (Bool × κ)} [IsFiniteMeasure Q] (f : Bool × κ → ℝ) :
    ∫ ω, f ω ∂Q = ∫ ω in news true, f ω ∂Q + ∫ ω in news false, f ω ∂Q := by
  rw [← integral_add_compl (measurableSet_news true) .of_finite]
  congr 3
  ext ω
  simp [news]

private theorem integral_news {Q : Measure (Bool × κ)} [IsFiniteMeasure Q] (f : Bool → ℝ) :
    ∫ ω, f ω.1 ∂Q = Q.real (news true) * f true + Q.real (news false) * f false := by
  have h (b : Bool) : ∫ ω in news b, f ω.1 ∂Q = Q.real (news b) * f b := by
    rw [setIntegral_congr_fun (g := fun _ ↦ f b) (measurableSet_news b)
      fun ω (hω : ω.1 = b) ↦ by simp only [hω], setIntegral_const, smul_eq_mul]
  rw [integral_eq_add, h, h]

private theorem measureReal_news_add {Q : Measure (Bool × κ)} [IsProbabilityMeasure Q] :
    Q.real (news true) + Q.real (news false) = 1 := by
  simpa using (integral_news (Q := Q) fun _ ↦ 1).symm

private theorem quoted_add (h : d < u) : quoted u d s true + quoted u d s false = 1 := by
  have := (sub_pos.2 h).ne'
  simp only [quoted, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

private theorem quoted_mean (h : d < u) :
    quoted u d s true * u + quoted u d s false * d = s := by
  have := (sub_pos.2 h).ne'
  simp only [quoted, ite_true, Bool.false_eq_true, ite_false]
  field_simp
  ring

private theorem quoted_pos (hd : d < s) (hu : s < u) (b : Bool) : 0 < quoted u d s b := by
  have := sub_pos.2 (hd.trans hu)
  have := sub_pos.2 hd
  have := sub_pos.2 hu
  cases b <;> simp only [quoted, ite_true, Bool.false_eq_true, ite_false] <;> positivity

/-! ### The pricing laws -/

section Laws

variable {T : ℝ≥0}

private theorem priceGain_listed (hT : 1 ≤ T) (t : ℝ≥0) (ω : Bool × κ) :
    (listed P u d s).priceGain T () t ω
      = if 1 ≤ t then (if ω.1 then u else d) - s else 0 := by
  have e : (0 : ℝ) < 1 ∧ (1 : ℝ) ≤ (min t T : ℝ≥0) ↔ 1 ≤ t := by
    rw [and_iff_right one_pos, NNReal.one_le_coe, le_min_iff, and_iff_left hT]
  simp only [listed, Market.priceGain_revealed, e]

private theorem isCadlag_listed (i : Unit) (ω : Bool × κ) :
    IsCadlag fun t ↦ (listed P u d s).deflated i (min t T) ω := by
  have h : IsCadlag fun t ↦ (listed P u d s).priceGain T () t ω
      + (listed P u d s).deflated i 0 ω :=
    (Market.isCadlagFiniteVariation_priceGain_revealed.cadlag ω).add .const
  simpa only [Market.priceGain, sub_add_cancel] using h

private theorem abs_priceGain_listed_le (hT : 1 ≤ T) (t : ℝ≥0) (ω : Bool × κ) :
    |(listed P u d s).priceGain T () t ω| ≤ |u - s| + |d - s| := by
  rw [priceGain_listed hT]
  split_ifs <;> simp [abs_nonneg, add_nonneg]

private theorem martingale_priceGain_listed (h : d < u) {Q : Measure (Bool × κ)}
    [IsProbabilityMeasure Q] (hQ : Q.real (news true) = quoted u d s true) :
    Martingale ((listed P u d s).priceGain T ()) (listed P u d s).𝓕 Q := by
  have hD : ∫ ω, (if ω.1 then u else d) ∂Q = s := by
    have h1 := measureReal_news_add (Q := Q)
    have h2 := quoted_add (s := s) h
    rw [integral_news (Q := Q) fun b ↦ if b then u else d, show Q.real (news false)
      = quoted u d s false by linarith, hQ]
    simpa using quoted_mean h
  have h1 : Martingale ((listed P u d s).deflated ()) (listed P u d s).𝓕 Q := by
    refine Market.martingale_deflated_revealed .of_finite (fun t ↦ ?_) ()
    by_cases ht : (t : ℝ) < 1
    · simp [ht, hD]
    · simp [ht]
  exact (martingale_min_of_martingale h1 T).sub (by
    simpa using martingale_min_of_martingale h1 0)

variable (hP : ∀ ω, P {ω} ≠ 0)

include hP

omit [Finite κ] [MeasurableSingletonClass κ] in
private theorem eq_empty_of_null {A : Set (Bool × κ)} (hA : P A = 0) : A = ∅ :=
  eq_empty_of_forall_notMem fun ω hω ↦ hP ω (measure_mono_null (singleton_subset_iff.2 hω) hA)

private theorem klDiv_ne_top [IsProbabilityMeasure P] {Q : Measure (Bool × κ)}
    [IsProbabilityMeasure Q] : klDiv Q P ≠ ∞ :=
  klDiv_ne_top_iff.2 ⟨.mk fun A _ hA ↦ by rw [eq_empty_of_null hP hA, measure_empty], .of_finite⟩

private theorem isComplete : (listed P u d s).𝓕.IsComplete (listed P u d s).P :=
  ⟨fun A hA t ↦ by
    rw [eq_empty_of_null hP hA]
    exact @MeasurableSet.empty _ (_)⟩

/-- **The pricing laws of the listed share** are the probabilities which give good news the
probability `(s - d) / (u - d)`. The law of the unlisted company, given the news, is free. -/
theorem mem_finiteEntropyPricingLaws_listed_iff [IsProbabilityMeasure P] (h : d < u) (hT : 1 ≤ T)
    {Q : Measure (Bool × κ)} : Q ∈ (listed P u d s).finiteEntropyPricingLaws T ↔
      IsProbabilityMeasure Q ∧ Q.real (news true) = quoted u d s true := by
  rw [Market.mem_finiteEntropyPricingLaws_iff]
  refine and_congr_right fun hQ ↦ ⟨fun ⟨_, hM⟩ ↦ ?_, fun hq ↦ ⟨klDiv_ne_top hP, fun _ ↦
    ProbabilityTheory.Martingale.IsLocalMartingale (martingale_priceGain_listed h hq) fun ω ↦
      Market.isCadlag_priceGain (isCadlag_listed () ω)⟩⟩
  have h1 := (bounded_localMartingale_is_martingale (hM ())
    ((listed P u d s).stronglyAdapted_priceGain T ()) (abs_priceGain_listed_le hT)).setIntegral_eq
      (zero_le (a := (1 : ℝ≥0))) .univ
  simp only [setIntegral_univ, priceGain_listed hT, le_refl, ite_true, nonpos_iff_eq_zero,
    one_ne_zero, ite_false, integral_zero] at h1
  rw [integral_news (Q := Q) fun b ↦ (if b then u else d) - s] at h1
  have h2 := measureReal_news_add (Q := Q)
  have := (sub_pos.2 h).ne'
  simp only [ite_true, Bool.false_eq_true, ite_false] at h1
  simp only [quoted, ite_true]
  rw [eq_div_iff this]
  linear_combination -h1 + (s - d) * h2

end Laws

/-! ### The optimal law -/

section Optimal

variable [IsProbabilityMeasure P] (hP : ∀ ω, P {ω} ≠ 0) (hd : d < s) (hu : s < u) (hγ : 0 < γ)

omit [Finite κ] [MeasurableSingletonClass κ] in
include hP in
private theorem news_ne_zero (b : Bool) : P (news b) ≠ 0 := by
  obtain ⟨ω⟩ := nonempty_of_isProbabilityMeasure P
  exact fun h ↦ hP (b, ω.2) (measure_mono_null (by simp [news]) h)

omit [Finite κ] [MeasurableSingletonClass κ] in
include hP in
private theorem news_pos (b : Bool) : 0 < P.real (news b) :=
  ENNReal.toReal_pos (news_ne_zero hP b) (measure_ne_top _ _)

omit [Finite κ] [MeasurableSingletonClass κ] [IsProbabilityMeasure P] in
private theorem integral_cond_news (f : Bool × κ → ℝ) (b : Bool) :
    ∫ ω, f ω ∂P[|news b] = (P.real (news b))⁻¹ * ∫ ω in news b, f ω ∂P := by
  rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  rfl

include hP hd hu hγ

private theorem setIntegral_exp_logDensity (b : Bool) :
    ∫ ω in news b, Real.exp (logDensity P u d s H γ ω) ∂P = quoted u d s b := by
  have hp := news_pos hP b
  have : IsProbabilityMeasure P[|news b] :=
    cond_isProbabilityMeasure (news_ne_zero hP b)
  have hI : 0 < ∫ ω, Real.exp (γ * H ω) ∂P[|news b] := integral_exp_pos .of_finite
  have e : ∫ ω in news b, Real.exp (logDensity P u d s H γ ω) ∂P = ∫ ω in news b,
      Real.exp (γ * H ω) * ((∫ ω, Real.exp (γ * H ω) ∂P[|news b])⁻¹
        * (quoted u d s b / P.real (news b))) ∂P := by
    refine setIntegral_congr_fun (measurableSet_news b) fun ω (hω : ω.1 = b) ↦ ?_
    simp only [logDensity, hω, certain, entropicRisk]
    rw [Real.exp_add, Real.exp_log (div_pos (quoted_pos hd hu b) hp), mul_sub,
      mul_inv_cancel_left₀ hγ.ne', Real.exp_sub, Real.exp_log hI]
    ring
  rw [e, integral_mul_const]
  rw [integral_cond_news] at hI ⊢
  have := (pos_of_mul_pos_right hI (inv_nonneg.2 hp.le)).ne'
  field_simp

private theorem integral_exp_logDensity :
    ∫ ω, Real.exp (logDensity P u d s H γ ω) ∂P = 1 := by
  rw [integral_eq_add, setIntegral_exp_logDensity hP hd hu hγ,
    setIntegral_exp_logDensity hP hd hu hγ, quoted_add (hd.trans hu)]

private theorem optimal_mem {T : ℝ≥0} (hT : 1 ≤ T) :
    P.tilted (logDensity P u d s H γ) ∈ (listed P u d s).finiteEntropyPricingLaws T := by
  refine (mem_finiteEntropyPricingLaws_listed_iff hP (hd.trans hu) hT).2
    ⟨isProbabilityMeasure_tilted .of_finite, ?_⟩
  rw [measureReal_def, tilted_apply_eq_ofReal_integral' _ (measurableSet_news true),
    integral_exp_logDensity hP hd hu hγ]
  simp only [div_one]
  rw [setIntegral_exp_logDensity hP hd hu hγ, ENNReal.toReal_ofReal (quoted_pos hd hu _).le]

omit [IsProbabilityMeasure P] hP hd hu hγ in
private theorem integral_logDensity {Q : Measure (Bool × κ)} [IsProbabilityMeasure Q] :
    ∫ ω, logDensity P u d s H γ ω ∂Q = γ * ∫ ω, H ω ∂Q
      + (Q.real (news true) * (Real.log (quoted u d s true / P.real (news true))
          - γ * certain P H γ true)
        + Q.real (news false) * (Real.log (quoted u d s false / P.real (news false))
          - γ * certain P H γ false)) := by
  rw [← integral_const_mul, ← integral_news (Q := Q) fun b ↦
    Real.log (quoted u d s b / P.real (news b)) - γ * certain P H γ b,
    ← integral_add .of_finite .of_finite]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  simp only [logDensity]
  ring

/-! ### The market fits the theorem -/

omit hγ in
/-- The hypotheses of the duality hold for the listed share. -/
private theorem hypotheses {T : ℝ≥0} (hT : 1 ≤ T) :
    (∀ i, IsIntegrator (listed P u d s).𝓕 (listed P u d s).P ((listed P u d s).priceGain T i)) ∧
      (∀ i, IsLocallyBounded (listed P u d s).𝓕 (listed P u d s).P (Function.uncurry fun t ω ↦
        (listed P u d s).priceGain T i t ω - (listed P u d s).priceGain T i 0 ω)) ∧
      ∃ Q ∈ localMartingaleLaws (listed P u d s).𝓕 (listed P u d s).P (fun i t ω ↦
        (listed P u d s).priceGain T i (min t T) ω - (listed P u d s).priceGain T i 0 ω),
        klDiv Q (listed P u d s).P ≠ ∞ := by
  have hQ := optimal_mem (H := 0) hP hd hu one_pos hT
  have : IsProbabilityMeasure (listed P u d s).P := inferInstanceAs (IsProbabilityMeasure P)
  refine Market.isIntegrator_isLocallyBounded_priceGain isCadlag_listed
    (fun _ ↦ isLocallyBounded_of_bounded (c := |u - s| + |d - s|) fun z ↦
      abs_priceGain_listed_le hT z.1 z.2) ⟨_, (Market.mem_localPricingLaws_iff isCadlag_listed).2
        ⟨⟨hQ.1, tilted_absolutelyContinuous _ _, absolutelyContinuous_tilted .of_finite⟩,
          (Market.mem_finiteEntropyPricingLaws_iff.1 hQ).2.2⟩, hQ.2.1⟩

omit hγ in
/-- The gain from one listed share is an integrator, so that it can be traded in continuous time. -/
theorem isIntegrator_listed {T : ℝ≥0} (hT : 1 ≤ T) (i : Unit) :
    IsIntegrator (listed P u d s).𝓕 P ((listed P u d s).priceGain T i) :=
  (hypotheses hP hd hu hT).1 i

end Optimal

/-! ### The seller's price -/

section Price

variable [IsProbabilityMeasure P] [hP : Fact (∀ ω, P {ω} ≠ 0)] {T : ℝ≥0}

instance : IsProbabilityMeasure (listed P u d s).P := ‹IsProbabilityMeasure P›

instance : (listed P u d s).𝓕.IsComplete P := isComplete hP.out

/-- **The seller's price**: the exponential indifference price of the payment `H`, when the seller
trades the listed share up to `T` with any predictable strategy whose gain is a martingale under
all pricing laws. The hypothesis `hS` holds by `isIntegrator_listed`. -/
noncomputable def sellerPrice
    (hS : ∀ i, IsIntegrator (listed P u d s).𝓕 P ((listed P u d s).priceGain T i))
    (H : Bool × κ → ℝ) (γ : ℝ) : ℝ :=
  exponentialSellerPrice P (entropyMartingaleGainsSubmodule hS T) H γ

variable (hd : d < s) (hu : s < u) (hT : 1 ≤ T)
  (hS : ∀ i, IsIntegrator (listed P u d s).𝓕 P ((listed P u d s).priceGain T i))

include hd hu hT

private theorem hedgedEntropicRisk_eq (hγ : 0 < γ) (H : Bool × κ → ℝ) :
    hedgedEntropicRisk P (entropyMartingaleGainsSubmodule hS T) H γ
      = quoted u d s true * certain P H γ true + quoted u d s false * certain P H γ false
        - γ⁻¹ * (quoted u d s true * Real.log (quoted u d s true / P.real (news true))
          + quoted u d s false * Real.log (quoted u d s false / P.real (news false))) := by
  obtain ⟨-, hb, hne⟩ := hypotheses hP.out hd hu hT
  refine (isLeast_isGreatest_hedgedEntropicRisk (H := H) hS hb hne hγ (lt_add_one γ) one_pos
    .of_finite .of_finite).2.unique ?_
  have hR := optimal_mem (H := H) hP.out hd hu hγ hT
  -- the mean of the log-density under a pricing law
  have key {Q : Measure (Bool × κ)} (hQ : Q ∈ (listed P u d s).finiteEntropyPricingLaws T) :
      ∫ ω, H ω ∂Q - γ⁻¹ * ∫ ω, logDensity P u d s H γ ω ∂Q
        = quoted u d s true * certain P H γ true + quoted u d s false * certain P H γ false
          - γ⁻¹ * (quoted u d s true * Real.log (quoted u d s true / P.real (news true))
            + quoted u d s false * Real.log (quoted u d s false / P.real (news false))) := by
    obtain ⟨hprob, hq⟩ := (mem_finiteEntropyPricingLaws_listed_iff hP.out (hd.trans hu) hT).1 hQ
    have h1 := measureReal_news_add (Q := Q)
    have h2 := quoted_add (s := s) (hd.trans hu)
    rw [integral_logDensity, hq, show Q.real (news false) = quoted u d s false by linarith]
    field_simp
    ring
  have hle {Q : Measure (Bool × κ)} [IsProbabilityMeasure Q] :
      ∫ ω, logDensity P u d s H γ ω ∂Q ≤ (klDiv Q P).toReal ∧
        (∫ ω, logDensity P u d s H γ ω ∂Q = (klDiv Q P).toReal ↔
          Q = P.tilted (logDensity P u d s H γ)) := by
    have h1 := integral_le_toReal_klDiv_add_log (Q := Q) (klDiv_ne_top hP.out)
      (Φ := logDensity P u d s H γ) .of_finite .of_finite
    have h2 := integral_eq_toReal_klDiv_add_log_iff (Q := Q) (klDiv_ne_top hP.out)
      (Φ := logDensity P u d s H γ) .of_finite .of_finite
    rw [integral_exp_logDensity hP.out hd hu hγ, Real.log_one, add_zero] at h1 h2
    exact ⟨h1, h2⟩
  constructor
  · have := hR.1
    refine ⟨_, hR, ?_⟩
    simp only [← hle.2.2 rfl, key hR]
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hQ.1
    rw [← key hQ]
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left hle.1 (inv_nonneg.2 hγ.le)) _

/-- **The price of a claim on the unlisted company.** The seller's price is the mean, under the
quoted probabilities of the news, of the seller's certainty equivalents given the news. -/
theorem sellerPrice_eq (hγ : 0 < γ) (H : Bool × κ → ℝ) : sellerPrice hS H γ
    = quoted u d s true * certain P H γ true + quoted u d s false * certain P H γ false := by
  have h0 (b : Bool) : certain P 0 γ b = 0 := by
    have : IsProbabilityMeasure P[|news b] := cond_isProbabilityMeasure (news_ne_zero hP.out b)
    simp [certain, entropicRisk]
  rw [sellerPrice, exponentialSellerPrice, hedgedEntropicRisk_eq hd hu hT hS hγ,
    hedgedEntropicRisk_eq hd hu hT hS hγ, h0, h0]
  ring

/-- **Small risk aversion.** The price tends to the mean of the claim in which the news has the
quoted probabilities, and the unlisted company has its real law given the news. -/
theorem tendsto_sellerPrice_zero (H : Bool × κ → ℝ) :
    Tendsto (fun γ ↦ sellerPrice hS H γ) (𝓝[>] 0)
      (𝓝 (quoted u d s true * ∫ ω, H ω ∂P[|news true]
        + quoted u d s false * ∫ ω, H ω ∂P[|news false])) := by
  have h (b : Bool) : Tendsto (fun γ ↦ certain P H γ b) (𝓝[>] 0) (𝓝 (∫ ω, H ω ∂P[|news b])) :=
    have : IsProbabilityMeasure P[|news b] := cond_isProbabilityMeasure (news_ne_zero hP.out b)
    tendsto_entropicRisk_zero_of_finite H
  refine (((h true).const_mul _).add ((h false).const_mul _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ
  exact (sellerPrice_eq hd hu hT hS hγ H).symm

/-- **Large risk aversion.** The price tends to the mean, under the quoted probabilities of the
news, of the largest payment given the news. -/
theorem tendsto_sellerPrice_atTop (H : Bool × κ → ℝ) :
    Tendsto (fun γ ↦ sellerPrice hS H γ) atTop
      (𝓝 (quoted u d s true * (⨆ x, H (true, x)) + quoted u d s false * ⨆ x, H (false, x))) := by
  have : Nonempty κ := (nonempty_of_isProbabilityMeasure P).map Prod.snd
  obtain ⟨-, hb, hne⟩ := hypotheses hP.out hd hu hT
  obtain ⟨Q₀, hQ₀, -⟩ := existsUnique_isMinEntropy_finiteEntropyMartingaleLaws hS hb hne
  refine tendsto_exponentialSellerPrice_atTop_of_isLUB hS hb hne hQ₀ (fun _ ↦ .of_finite)
    (IsGreatest.isLUB ⟨?_, ?_⟩)
  · -- the whole mass on the worst scenario given the news
    obtain ⟨x, hx⟩ := exists_eq_ciSup_of_finite (f := fun x ↦ H (true, x))
    obtain ⟨y, hy⟩ := exists_eq_ciSup_of_finite (f := fun x ↦ H (false, x))
    have h1 := (quoted_pos hd hu true).le
    have h2 := (quoted_pos hd hu false).le
    refine ⟨ENNReal.ofReal (quoted u d s true) • Measure.dirac (true, x)
      + ENNReal.ofReal (quoted u d s false) • Measure.dirac (false, y),
      (mem_finiteEntropyPricingLaws_listed_iff hP.out (hd.trans hu) hT).2 ⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [← ENNReal.ofReal_add h1 h2, quoted_add (hd.trans hu)]
    · simp [measureReal_def, news, h1]
    · simp only
      rw [integral_add_measure (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top)
        (Integrable.of_finite.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, hx, hy, ENNReal.toReal_ofReal h1,
        ENNReal.toReal_ofReal h2, smul_eq_mul, smul_eq_mul]
  · rintro _ ⟨Q, hQ, rfl⟩
    obtain ⟨hprob, hq⟩ := (mem_finiteEntropyPricingLaws_listed_iff hP.out (hd.trans hu) hT).1 hQ
    have h1 := measureReal_news_add (Q := Q)
    have h2 := quoted_add (s := s) (hd.trans hu)
    rw [← hq, ← show Q.real (news false) = quoted u d s false by linarith,
      ← integral_news (Q := Q) fun b ↦ ⨆ x, H (b, x)]
    exact integral_mono .of_finite .of_finite fun ω ↦
      le_ciSup (f := fun x ↦ H (ω.1, x)) (finite_range _).bddAbove ω.2

end Price

omit [Finite κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] in
/-- **The limit is the cost of full cover.** The capital of `tendsto_sellerPrice_atTop` is the least
one with which the seller, holding a fixed number `n` of listed shares, can pay the claim in every
scenario. -/
theorem isLeast_cover [Finite κ] [Nonempty κ] (hd : d < s) (hu : s < u) (H : Bool × κ → ℝ) :
    IsLeast {a : ℝ | ∃ n : ℝ, ∀ ω, H ω ≤ a + n * ((if ω.1 then u else d) - s)}
      (quoted u d s true * (⨆ x, H (true, x)) + quoted u d s false * ⨆ x, H (false, x)) := by
  constructor
  · refine ⟨((⨆ x, H (true, x)) - ⨆ x, H (false, x)) / (u - d), fun ⟨b, x⟩ ↦
      (le_ciSup (f := fun x ↦ H (b, x)) (finite_range _).bddAbove x).trans_eq ?_⟩
    have := (sub_pos.2 (hd.trans hu)).ne'
    cases b <;> simp only [quoted, ite_true, Bool.false_eq_true, ite_false] <;> field_simp <;> ring
  · rintro a ⟨n, h⟩
    have h0 (b : Bool) : ⨆ x, H (b, x) ≤ a + n * ((if b then u else d) - s) :=
      ciSup_le fun x ↦ h (b, x)
    have h1 := mul_le_mul_of_nonneg_left (h0 true) (quoted_pos hd hu true).le
    have h2 := mul_le_mul_of_nonneg_left (h0 false) (quoted_pos hd hu false).le
    simp only [ite_true, Bool.false_eq_true, ite_false] at h1 h2
    have e : quoted u d s true * (a + n * (u - s)) +
        quoted u d s false * (a + n * (d - s)) = a := by
      linear_combination (a - n * s) * quoted_add (s := s) (hd.trans hu)
        + n * quoted_mean (s := s) (hd.trans hu)
    linarith

end MathFinLib.Examples.UnlistedClaim
