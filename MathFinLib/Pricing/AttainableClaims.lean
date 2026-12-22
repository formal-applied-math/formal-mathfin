/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.GeneralAttainability
public import MathFinLib.Pricing.FTAP.TradedGainsSubmodule
public import MathFinLib.Pricing.VarianceOptimalHedge

/-!
# Attainable claims in a finite-state market

A single discounted claim can be replicated even in an incomplete market. In a finite-state,
finite-horizon market with full support and no arbitrage, a claim is attainable exactly when
all equivalent martingale measures give it the same expectation, its mean-square hedging error
can be made zero, or its upper and lower prices over equivalent martingale measures agree.

Projecting on the sum of the constant claims and the subspace of traded gains leaves a residual
orthogonal to both cash and gains. A small perturbation of an equivalent martingale measure by
a density of the form `1 + ε * residual` leaves it a probability and prices gains at zero. The
change in the claim's price is ε times the expected squared residual.

On a general probability space the criterion is `predictablyReplicates_iff_forall_isEMM_integral_eq`
(`MathFinLib.Pricing.FTAP.GeneralAttainability`), for finitely many assets. Here the holdings are
bounded, replication is state by state, and the prices may take values in any Hilbert space.
`isAttainableClaim_iff_exists_predictablyReplicates` identifies the two notions of replication.

## Main definitions

* `IsAttainableClaim`: the claim is a constant initial capital plus a traded gain.

## Main results

* `isAttainableClaim_iff_predictable`
* `isAttainableClaim_iff_exists_predictablyReplicates`
* `isAttainableClaim_iff_isVarianceOptimal_zero`
* `exists_isEMM_integral_lt_and_gt_of_not_isAttainableClaim`
* `attainableClaim_characterization`

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010],
  Theorem 1.1 for centered claims. Here the measure space has finitely many states.

## Tags

attainable claims, replication, incomplete market, equivalent martingale measure,
variance-optimal hedge, hedging residual, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- A discounted claim is attainable when a constant initial capital and the gains of a
self-financing strategy with bounded predictable holdings reproduce it pointwise. -/
def IsAttainableClaim (𝓕 : Filtration ℕ mΩ) (S : ℕ → Ω → F) (T : ℕ) (X : Ω → ℝ) : Prop :=
  X ∈ tradedGainsSubmodule 𝓕 S T ⊔ ℝ ∙ (1 : Ω → ℝ)

variable {𝓕 : Filtration ℕ mΩ} {S : ℕ → Ω → F} {T : ℕ} {X : Ω → ℝ}

/-- Attainability gives a bounded predictable trading strategy that replicates the claim
state by state. -/
theorem isAttainableClaim_iff_predictable :
    IsAttainableClaim 𝓕 S T X ↔ ∃ (c : ℝ) (φ : ℕ → Ω → F),
      (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
        (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
        X = fun ω ↦ c + martingaleTransform φ S T ω := by
  rw [IsAttainableClaim, mem_sup_span_one_iff]
  constructor
  · rintro ⟨c, g, hg, hX⟩
    obtain ⟨φ, hφ, hK, rfl⟩ := mem_tradedGainsSubmodule.mp hg
    exact ⟨c, φ, hφ, hK, hX⟩
  · rintro ⟨c, φ, hφ, hK, hX⟩
    exact ⟨c, _, martingaleTransform_mem_tradedGains hφ hK, hX⟩

section Finite

variable [Finite Ω] [MeasurableSingletonClass Ω] {P Q : Measure Ω}

omit [MeasurableSingletonClass Ω] in
/-- With finitely many states of positive probability, attainability is almost sure replication by
predictable holdings from some capital: every such strategy is bounded, and almost sure equality
is equality. -/
theorem isAttainableClaim_iff_exists_predictablyReplicates (hP : ∀ ω, 0 < P {ω}) :
    IsAttainableClaim 𝓕 S T X ↔ ∃ c, PredictablyReplicates 𝓕 P S T X c := by
  rw [isAttainableClaim_iff_predictable]
  refine exists_congr fun c ↦ exists_congr fun φ ↦ and_congr_right fun _ ↦
    ⟨fun h ↦ .of_eq h.2, fun h ↦ ⟨?_, funext fun ω ↦ ae_iff_of_countable.1 h ω (hP ω).ne'⟩⟩
  obtain ⟨K, hK⟩ := (Set.finite_range fun p : Fin (T + 1) × Ω ↦ ‖φ p.1 p.2‖).bddAbove
  exact ⟨K, fun n hn ω ↦ hK ⟨(⟨n, Nat.lt_succ_of_le hn⟩, ω), rfl⟩⟩

/-- A finite-state claim is attainable exactly when a variance-optimal hedge of its discounted
payoff has zero squared residual. The least-squares measure can be any finite full-support law. -/
theorem isAttainableClaim_iff_isVarianceOptimal_zero [IsFiniteMeasure Q] (hQ : ∀ ω, 0 < Q {ω}) :
    IsAttainableClaim 𝓕 S T X ↔
      ∃ c : ℝ, ∃ g : Ω → ℝ, IsVarianceOptimal Q (tradedGainsSubmodule 𝓕 S T) X c g ∧
        ∫ ω, (X ω - (c + g ω)) ^ 2 ∂Q = 0 := by
  rw [IsAttainableClaim, mem_sup_span_one_iff]
  constructor
  · rintro ⟨c, g, hg, rfl⟩
    refine ⟨c, g, ⟨hg, ?_⟩, by simp⟩
    intro c' g' _
    simpa using (integral_nonneg (μ := Q) fun ω ↦ sq_nonneg (c + g ω - (c' + g' ω)))
  · rintro ⟨c, g, hmin, hz⟩
    have hzero := eq_zero_of_integral_sq_eq_zero Q hQ hz
    exact ⟨c, g, hmin.1, funext fun ω ↦ sub_eq_zero.mp (congrFun hzero ω)⟩

variable [CompleteSpace F]

omit [Finite Ω] [MeasurableSingletonClass Ω] in
/-- Under an equivalent martingale measure, replication by capital `c` and a traded gain fixes
the discounted price at `c`. -/
theorem IsEMM.integral_eq_of_traded_replication (hQ : IsEMM 𝓕 P S T Q) {c : ℝ} {g : Ω → ℝ}
    (hg : g ∈ tradedGainsSubmodule 𝓕 S T) (hX : X = fun ω ↦ c + g ω) :
    ∫ ω, X ω ∂Q = c := by
  have := hQ.isProb
  obtain ⟨hint, hvanish⟩ := hQ.integrable_and_integral_gains hg
  exact integral_eq_of_replicates hQ.ac hint hvanish (.of_eq hX)

/-- A small density perturbation in a direction orthogonal to cash and all traded gains
preserves the martingale measure. Its effect on a claim's price is the pairing with that
direction times the perturbation size. -/
private theorem exists_isEMM_shift_integral (hQ : IsEMM 𝓕 P S T Q) (R : Ω → ℝ)
    (hmean : ∫ ω, R ω ∂Q = 0)
    (hort : ∀ g ∈ tradedGainsSubmodule 𝓕 S T, ∫ ω, R ω * g ω ∂Q = 0)
    (X : Ω → ℝ) :
    ∃ ε > 0, ∃ Q', IsEMM 𝓕 P S T Q' ∧
      ∫ ω, X ω ∂Q' = (∫ ω, X ω ∂Q) + ε * ∫ ω, R ω * X ω ∂Q := by
  have := hQ.isProb
  obtain ⟨ε, hε, hpos⟩ := exists_pos_add_mul_pos (fun _ : Ω ↦ zero_lt_one) R
  let D : Ω → ℝ := fun ω ↦ 1 + ε * R ω
  let Q' := Q.withDensity (fun ω ↦ ENNReal.ofReal (D ω))
  have hi (f : Ω → ℝ) : Integrable f Q := Integrable.of_finite
  have hsum : ∫ ω, D ω ∂Q = 1 := by
    change ∫ ω, ((1 : ℝ) + ε * R ω) ∂Q = 1
    rw [integral_add (hi _) (hi _), integral_const_mul, hmean]
    simp
  have hQQ' : IsEquivProbMeasure Q Q' := isEquivProbMeasure_withDensity Q hpos (hi D) hsum
  have hPQ' : IsEquivProbMeasure P Q' :=
    ⟨hQQ'.isProb, hQQ'.ac.trans hQ.ac, hQ.ac'.trans hQQ'.ac'⟩
  have hprice (Y : Ω → ℝ) :
      ∫ ω, Y ω ∂Q' = (∫ ω, Y ω ∂Q) + ε * ∫ ω, R ω * Y ω ∂Q := by
    change ∫ ω, Y ω ∂Q.withDensity (fun ω ↦ ENNReal.ofReal (D ω)) = _
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_of_finite _)
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hreal (ω : Ω) : (ENNReal.ofReal (D ω)).toReal = D ω := ENNReal.toReal_ofReal (hpos ω).le
    simp_rw [hreal, smul_eq_mul]
    have hsplit (ω : Ω) : D ω * Y ω = Y ω + ε * (R ω * Y ω) := by dsimp [D]; ring
    simp_rw [hsplit]
    rw [integral_add (hi _) (hi _), integral_const_mul]
  refine ⟨ε, hε, Q', (isEMM_iff_integral_tradedGainsSubmodule_eq_zero
    (fun _ ht ↦ hQ.adapted ht) hPQ').2 ?_, hprice X⟩
  intro g hg
  rw [hprice, (hQ.integrable_and_integral_gains hg).2, hort g hg, mul_zero, add_zero]

/-- Every EMM price of an unattainable claim lies strictly between two other EMM prices. The
directions of perturbation are the least-squares residual on terminal wealth and its negative. -/
theorem exists_isEMM_integral_lt_and_gt_of_not_isAttainableClaim
    (hP : ∀ ω, 0 < P {ω}) (hQ : IsEMM 𝓕 P S T Q) (hX : ¬ IsAttainableClaim 𝓕 S T X) :
    (∃ Q', IsEMM 𝓕 P S T Q' ∧ (∫ ω, X ω ∂Q') < ∫ ω, X ω ∂Q) ∧
      ∃ Q', IsEMM 𝓕 P S T Q' ∧ (∫ ω, X ω ∂Q) < ∫ ω, X ω ∂Q' := by
  have := hQ.isProb
  let G := tradedGainsSubmodule 𝓕 S T
  let W := G ⊔ ℝ ∙ (1 : Ω → ℝ)
  obtain ⟨w, hw, hort⟩ := exists_integral_mul_eq_zero Q W X
  let R : Ω → ℝ := X - w
  have hmean : ∫ ω, R ω ∂Q = 0 := by
    simpa [R] using hort 1 (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))
  have hgain (g : Ω → ℝ) (hg : g ∈ G) : ∫ ω, R ω * g ω ∂Q = 0 :=
    hort g (Submodule.mem_sup_left hg)
  have hpositive : 0 < ∫ ω, R ω ^ 2 ∂Q := lt_of_le_of_ne
    (integral_nonneg fun _ ↦ sq_nonneg _) fun hzero ↦ by
      have hQpos (ω : Ω) : 0 < Q {ω} :=
        pos_iff_ne_zero.mpr fun h ↦ (hP ω).ne' (hQ.ac' h)
      have hR := eq_zero_of_integral_sq_eq_zero Q hQpos hzero.symm
      apply hX
      change X ∈ W
      rwa [sub_eq_zero.mp hR]
  have hcov : ∫ ω, R ω * X ω ∂Q = ∫ ω, R ω ^ 2 ∂Q := by
    have heq (ω : Ω) : R ω * X ω = R ω ^ 2 + R ω * w ω := by
      simp only [R, Pi.sub_apply]
      ring
    simp_rw [heq]
    have horthogonal : ∫ ω, R ω * w ω ∂Q = 0 := hort w hw
    rw [integral_add Integrable.of_finite Integrable.of_finite, horthogonal, add_zero]
  obtain ⟨ε₁, hε₁, Q₁, hQ₁, heq₁⟩ := exists_isEMM_shift_integral hQ (-R)
    (by simp [integral_neg, hmean])
    (fun g hg ↦ by simp [neg_mul, integral_neg, hgain g hg]) X
  obtain ⟨ε₂, hε₂, Q₂, hQ₂, heq₂⟩ := exists_isEMM_shift_integral hQ R hmean hgain X
  simp only [Pi.neg_apply, neg_mul, integral_neg, hcov] at heq₁
  rw [hcov] at heq₂
  exact ⟨⟨Q₁, hQ₁, heq₁.trans_lt (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg hε₁
      (neg_neg_of_pos hpositive)))⟩,
    ⟨Q₂, hQ₂, (lt_add_of_pos_right _ (mul_pos hε₂ hpositive)).trans_eq heq₂.symm⟩⟩

/-- Characterisation of attainability by the law of one price across all equivalent martingale
measures, using one equivalent martingale measure as the reference price. -/
theorem isAttainableClaim_iff_emmPrice_eq (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q) :
    IsAttainableClaim 𝓕 S T X ↔
      ∀ Q', IsEMM 𝓕 P S T Q' → (∫ ω, X ω ∂Q') = ∫ ω, X ω ∂Q := by
  constructor
  · intro hX Q' hQ'
    obtain ⟨c, g, hg, hrep⟩ := (mem_sup_span_one_iff _ _).1 hX
    exact (hQ'.integral_eq_of_traded_replication hg hrep).trans
      (hQ.integral_eq_of_traded_replication hg hrep).symm
  · intro h
    by_contra hX
    obtain ⟨Q', hQ', hlt⟩ := (exists_isEMM_integral_lt_and_gt_of_not_isAttainableClaim hP hQ hX).1
    exact hlt.ne (h Q' hQ')

/-- On a finite state space with an equivalent martingale measure, the claim is attainable
exactly when its lower and upper prices over equivalent martingale measures coincide. -/
theorem isAttainableClaim_iff_sInf_emmPriceRange_eq_sSup (hP : ∀ ω, 0 < P {ω})
    (hQ : IsEMM 𝓕 P S T Q) :
    IsAttainableClaim 𝓕 S T X ↔
      sInf (emmPriceRange 𝓕 P S T X) = sSup (emmPriceRange 𝓕 P S T X) := by
  rw [isAttainableClaim_iff_emmPrice_eq hP hQ]
  constructor
  · intro h
    have hrange : emmPriceRange 𝓕 P S T X = {∫ ω, X ω ∂Q} := by
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.2 ⟨Q, hQ, rfl⟩)
      rintro _ ⟨Q', hQ', rfl⟩
      exact Set.mem_singleton_iff.2 (h Q' hQ')
    rw [hrange, csInf_singleton, csSup_singleton]
  · intro h Q' hQ'
    obtain ⟨hb, ha⟩ := emmPriceRange_bounded 𝓕 P S T X
    have h₁ : (∫ ω, X ω ∂Q) ∈ emmPriceRange 𝓕 P S T X := ⟨Q, hQ, rfl⟩
    have h₂ : (∫ ω, X ω ∂Q') ∈ emmPriceRange 𝓕 P S T X := ⟨Q', hQ', rfl⟩
    exact le_antisymm ((le_csSup ha h₂).trans (h.ge.trans (csInf_le hb h₁)))
      ((le_csSup ha h₁).trans (h.ge.trans (csInf_le hb h₂)))

/-- In a finite-state arbitrage-free market, a discounted claim is attainable iff equivalent
martingale measures agree on its price, iff a variance-optimal hedge has zero residual under
each such measure, and iff the lower and upper martingale prices coincide. -/
theorem attainableClaim_characterization [Nonempty Ω]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hP : ∀ ω, 0 < P {ω})
    (hNA : NoArbitrage 𝓕 P S T) (X : Ω → ℝ) :
    (IsAttainableClaim 𝓕 S T X ↔
      ∀ Q₁ Q₂, IsEMM 𝓕 P S T Q₁ → IsEMM 𝓕 P S T Q₂ →
        (∫ ω, X ω ∂Q₁) = ∫ ω, X ω ∂Q₂) ∧
    (IsAttainableClaim 𝓕 S T X ↔
      ∀ Q, IsEMM 𝓕 P S T Q →
        ∃ c : ℝ, ∃ g : Ω → ℝ, IsVarianceOptimal Q (tradedGainsSubmodule 𝓕 S T) X c g ∧
          ∫ ω, (X ω - (c + g ω)) ^ 2 ∂Q = 0) ∧
    (IsAttainableClaim 𝓕 S T X ↔
      sInf (emmPriceRange 𝓕 P S T X) = sSup (emmPriceRange 𝓕 P S T X)) := by
  obtain ⟨Q₀, hQ₀⟩ := (ftap_finite_tradedGains hS hP).1 hNA
  have hone (Q : Measure Ω) (hQ : IsEMM 𝓕 P S T Q) :=
    isAttainableClaim_iff_emmPrice_eq (X := X) hP hQ
  have hvar (Q : Measure Ω) (hQ : IsEMM 𝓕 P S T Q) :=
    haveI := hQ.isProb
    isAttainableClaim_iff_isVarianceOptimal_zero (𝓕 := 𝓕) (S := S) (T := T) (X := X)
      (fun ω ↦ pos_iff_ne_zero.mpr fun h ↦ (hP ω).ne' (hQ.ac' h))
  exact ⟨⟨fun hX Q₁ Q₂ h₁ h₂ ↦ (hone Q₂ h₂).1 hX Q₁ h₁,
      fun h ↦ (hone Q₀ hQ₀).2 fun Q hQ ↦ h Q Q₀ hQ hQ₀⟩,
    ⟨fun hX Q hQ ↦ (hvar Q hQ).1 hX, fun h ↦ (hvar Q₀ hQ₀).2 (h Q₀ hQ₀)⟩,
    isAttainableClaim_iff_sInf_emmPriceRange_eq_sSup hP hQ₀⟩

end Finite

end MathFinLib
