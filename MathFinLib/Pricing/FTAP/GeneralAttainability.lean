/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.DalangMortonWillinger
public import MathFinLib.Pricing.FTAP.PredictableHedge
public import MathFinLib.Probability.Martingales.AffineChange
public import MathFinLib.Probability.Martingales.ConditionalSpan

/-!
# Attainability of discounted claims on a general state space

In an arbitrage-free market on a probability space, a measurable discounted claim is replicated
from capital `c` by predictable holdings, bounded or not, exactly when every equivalent
martingale measure integrating it gives it price `c`. A finite horizon and
finitely many traded assets suffice. Initial and terminal information need not be trivial and
maximal, respectively. Invariance forces the initial conditional value to be constant and the
claim to agree almost surely with its terminal conditional value.

The proof tests one increment of the conditional value process at a time. A bounded direction
with zero conditional mean orthogonal to the contemporaneous price increments generates
equivalent martingale measures by affine changes of law. The conditional spanning lemma then
represents that increment as trading gains. The extra comparisons at initial and terminal
information have just the constant in their spanning family.

## Main definitions

* `PredictablyReplicates`: constant initial capital and finitely many predictable positions
  reproduce a discounted claim almost surely.

## Main results

* `exists_isEMM_integrable_claim`: no arbitrage supplies an equivalent martingale measure
  integrating any given measurable real claim.
* `predictablyReplicates_iff_forall_isEMM_integral_eq`: replication is equivalent to price
  invariance over precisely the martingale measures integrating the claim.

## References

* [M. R. Tehranchi, *Characterizing attainable claims: a new proof*][Tehranchi2010], Theorem 1.1
  (stated there for trivial initial information, a terminal σ-algebra equal to the ambient one
  and capital `0`). The argument here is a different one: it does not use his exponential
  representation of martingale densities (Theorem 1.2).

## Tags

attainable claims, incomplete market, replication, equivalent martingale measure, JEL G13,
MSC 91G20, MSC 60G42
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal InnerProductSpace

namespace MathFinLib

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
  {S : ℕ → Ω → F} {T : ℕ} {X : Ω → ℝ} {c : ℝ}

/-- From capital `c`, a finite-horizon self-financing strategy with predictable holdings
reproduces `X` almost surely. Its holdings need not be bounded. -/
def PredictablyReplicates (𝓕 : Filtration ℕ mΩ) (P : Measure Ω) (S : ℕ → Ω → F) (T : ℕ)
    (X : Ω → ℝ) (c : ℝ) : Prop :=
  ∃ φ : ℕ → Ω → F, (∀ t < T, StronglyMeasurable[𝓕 t] (φ (t + 1))) ∧
    X =ᵐ[P] fun ω ↦ c + martingaleTransform φ S T ω

omit [CompleteSpace F] in
/-- No arbitrage gives an equivalent martingale measure integrating a prescribed measurable
real claim. Dampen the reference measure by the claim before applying the bounded-density
Dalang–Morton–Willinger theorem. -/
theorem exists_isEMM_integrable_claim [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [IsProbabilityMeasure P] (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) (hXm : Measurable X) :
    ∃ Q, IsEMM 𝓕 P S T Q ∧ Integrable X Q := by
  obtain ⟨ν, hν, hPν, hXi⟩ := exists_integrable_equivalent
    (P := P) (𝓕 := Filtration.const (ι := ℕ) mΩ le_rfl) (S := fun _ ↦ X) (T := 0)
    (fun _ _ ↦ hXm.stronglyMeasurable)
  have := isFiniteMeasure_of_le P hν
  have hν0 : ν Set.univ ≠ 0 := fun h ↦ by simpa using hPν h
  have hc0 : (ν Set.univ)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (measure_ne_top _ _)
  have hcT : (ν Set.univ)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 hν0
  let R : Measure Ω := (ν Set.univ)⁻¹ • ν
  have hRν : R ≪ ν := fun A hA ↦ by simp [R, hA]
  have hR : IsEquivProbMeasure P R :=
    ⟨⟨by simp [R, ENNReal.inv_mul_cancel hν0 (measure_ne_top _ _)]⟩,
      hRν.trans (Measure.absolutelyContinuous_of_le hν),
      hPν.trans (Measure.absolutelyContinuous_smul hc0)⟩
  have := hR.isProb
  have hRna : NoArbitrage 𝓕 R S T := fun φ hφ hb hp ↦
    hR.ac.ae_eq (hNA φ hφ hb (hR.ac'.ae_le hp))
  obtain ⟨Q, hQ, C, hC, hCQ⟩ := exists_isEMM_le_smul_of_noArbitrage hS hRna
  exact ⟨Q, ⟨hQ.toIsEquivProbMeasure.comp hR, hQ.martingale⟩,
    (((hXi 0 le_rfl).smul_measure hcT).smul_measure hC).mono_measure hCQ⟩

/-- An equivalent martingale measure has zero conditional expected discounted price increment. -/
theorem IsEMM.condExp_increment_eq_zero (hQ : IsEMM 𝓕 P S T Q) {t : ℕ} (ht : t < T) :
    Q[S (t + 1) - S t | 𝓕 t] =ᵐ[Q] 0 := by
  have := hQ.isProb
  calc
    _ =ᵐ[Q] Q[S (t + 1) | 𝓕 t] - Q[S t | 𝓕 t] :=
      condExp_sub (hQ.integrable ht) (hQ.integrable ht.le) _
    _ =ᵐ[Q] 0 := by
      rw [condExp_of_stronglyMeasurable (𝓕.le t) (hQ.adapted ht.le) (hQ.integrable ht.le),
        ← sub_self (S t)]
      exact (hQ.condExp_eq t.le_succ ht).sub EventuallyEq.rfl

/-- If the direction of a small affine change has mean zero and conditionally annihilates
each traded increment, the change preserves the equivalent martingale measure. -/
theorem IsEMM.affineTilt (hQ : IsEMM 𝓕 P S T Q) {z : Ω → ℝ} {C ε : ℝ}
    (hzm : Measurable z) (hz : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C) (hε : |ε| * C < 1)
    (hz0 : (∫ ω, z ω ∂Q) = 0)
    (hcross : ∀ t < T, Q[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[Q] 0) :
    IsEMM 𝓕 P S T (MathFinLib.affineTilt Q z ε) := by
  have := hQ.isProb
  let R := MathFinLib.affineTilt Q z ε
  have hR : IsEquivProbMeasure Q R := isEquivProbMeasure_affineTilt hzm hz hε hz0
  have := hR.isProb
  have hi (t : ℕ) (ht : t ≤ T) : Integrable (S t) R :=
    (integrable_and_integral_affineTilt hzm hz hε (S t) (hQ.integrable ht)).1
  refine IsEMM.of_condExp_succ (hR.comp hQ.toIsEquivProbMeasure)
    (fun _ ↦ hQ.adapted) hi fun t ht ↦ ?_
  refine ae_eq_condExp_of_forall_setIntegral_eq (𝓕.le t) (hi (t + 1) ht)
    (fun _ _ _ ↦ (hi t ht.le).integrableOn) (fun A hA _ ↦ ?_)
    (hQ.adapted ht.le).aestronglyMeasurable
  have hAm := 𝓕.le t _ hA
  let d := S (t + 1) - S t
  have hd : Integrable d Q := (hQ.integrable ht).sub (hQ.integrable ht.le)
  have hzd : Integrable (z • d) Q := hd.bdd_smul C hzm.aestronglyMeasurable hz
  have hzdi : z • A.indicator d = A.indicator (z • d) := by
    funext ω
    by_cases hw : ω ∈ A <;> simp [hw]
  have h0 : (∫ ω, A.indicator d ω ∂Q) = 0 := by
    rw [integral_indicator hAm, ← setIntegral_condExp (𝓕.le t) hd hA]
    exact (integral_congr_ae (ae_restrict_of_ae (hQ.condExp_increment_eq_zero ht))).trans (by simp)
  have h1 : (∫ ω, (z • A.indicator d) ω ∂Q) = 0 := by
    rw [hzdi, integral_indicator hAm, ← setIntegral_condExp (𝓕.le t) hzd hA]
    exact (integral_congr_ae (ae_restrict_of_ae (hcross t ht))).trans (by simp)
  have h2 := (integrable_and_integral_affineTilt hzm hz hε (A.indicator d) (hd.indicator hAm)).2
  change (∫ ω, A.indicator d ω ∂R) = _ at h2
  rw [h0, show (fun ω ↦ z ω • A.indicator d ω) = z • A.indicator d from rfl, h1,
    smul_zero, add_zero, integral_indicator hAm] at h2
  exact (sub_eq_zero.mp (by
    rwa [show (fun ω ↦ d ω) = (fun ω ↦ S (t + 1) ω - S t ω) from rfl,
      integral_sub (hi (t + 1) ht).integrableOn (hi t ht.le).integrableOn] at h2)).symm

/-- An essentially bounded measurable direction with zero expectation and zero conditional
pairing with every price increment. Small affine changes in either sign preserve cash and
traded prices. -/
structure IsMartingaleTiltDirection (𝓕 : Filtration ℕ mΩ) (Q : Measure Ω)
    (S : ℕ → Ω → F) (T : ℕ) (z : Ω → ℝ) : Prop where
  measurable : Measurable z
  bounded : MemLp z ∞ Q
  centered : (∫ ω, z ω ∂Q) = 0
  condExp_smul_increment : ∀ t < T, Q[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[Q] 0

omit [CompleteSpace F] in
/-- Bounded directions invisible to trade and cash have zero pairing with a claim whose price
is unchanged under every such affine change of the reference martingale measure. -/
private theorem integral_mul_eq_zero_of_affine_prices (hX : Integrable X Q)
    (hprice : ∀ (z : Ω → ℝ) (ε : ℝ), IsMartingaleTiltDirection 𝓕 Q S T z →
      |ε| * lpNorm z ∞ Q < 1 →
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) = ∫ ω, X ω ∂Q)
    {z : Ω → ℝ} (hzm : Measurable z) (hz : MemLp z ∞ Q) (hz0 : ∫ ω, z ω ∂Q = 0)
    (hcross : ∀ t < T, Q[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[Q] 0) :
    ∫ ω, z ω * X ω ∂Q = 0 := by
  let C := lpNorm z ∞ Q
  let ε : ℝ := (1 + |C|)⁻¹
  have hpos : 0 < 1 + |C| := by positivity
  have hε : 0 < ε := inv_pos.mpr hpos
  have hsmall : |ε| * C < 1 := by
    rw [abs_of_pos hε, inv_mul_lt_iff₀ hpos, mul_one]
    linarith [le_abs_self C]
  have hb : ∀ᵐ ω ∂Q, ‖z ω‖ ≤ C := ae_le_lpNorm_exponent_top hz
  have hv := (integrable_and_integral_affineTilt hzm hb hsmall X hX).2
  rw [hprice z ε ⟨hzm, hz, hz0, hcross⟩ hsmall] at hv
  apply (mul_eq_zero.mp ?_).resolve_left hε.ne'
  simp only [smul_eq_mul] at hv
  linarith

/-- Earlier increments are already observable at the beginning of the tested information step.
Later increments have a known multiplier at the time they are traded. -/
private theorem IsEMM.condExp_test_increment (hQ : IsEMM 𝓕 P S T Q)
    {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ mΩ)
    {z : Ω → ℝ} (hzm : StronglyMeasurable[g] z) (hz : MemLp z ∞ Q)
    (hz0 : Q[z | m] =ᵐ[Q] 0) {t : ℕ} (ht : t < T)
    (hstep : 𝓕 (t + 1) ≤ m ∨ g ≤ 𝓕 t) :
    Q[z • (S (t + 1) - S t) | 𝓕 t] =ᵐ[Q] 0 := by
  have := hQ.isProb
  let d := S (t + 1) - S t
  have hi : Integrable d Q := (hQ.integrable ht).sub (hQ.integrable ht.le)
  have hzi : Integrable (z • d) Q := hi.smul_of_top_right hz
  rcases hstep with hbefore | hafter
  · have hb : 𝓕 t ≤ m := (𝓕.mono t.le_succ).trans hbefore
    have hdm : StronglyMeasurable[m] d :=
      ((hQ.adapted ht).mono hbefore).sub ((hQ.adapted ht.le).mono hb)
    have h : Q[z • d | m] =ᵐ[Q] 0 := by
      refine (condExp_smul_of_aestronglyMeasurable_right (hz.integrable le_top)
        hzi hdm.aestronglyMeasurable).trans ?_
      filter_upwards [hz0] with ω hω
      change Q[z | m] ω = 0 at hω
      simp [hω]
    exact (condExp_condExp_of_le hb (hmg.trans hg)).symm.trans
      ((condExp_congr_ae h).trans (by rw [condExp_zero]))
  · refine (condExp_smul_of_aestronglyMeasurable_left
      (hzm.mono hafter).aestronglyMeasurable hzi hi).trans ?_
    filter_upwards [hQ.condExp_increment_eq_zero ht] with ω hω
    change Q[d | 𝓕 t] ω = 0 at hω
    simp [hω]

/-- Localising a price test on any event in the earlier information gives conditional
orthogonality to the increment in the claim's conditional value. -/
private theorem IsEMM.condExp_mark_sub_condExp_of_affine_prices (hQ : IsEMM 𝓕 P S T Q)
    (hX : Integrable X Q)
    (hprice : ∀ (z : Ω → ℝ) (ε : ℝ), IsMartingaleTiltDirection 𝓕 Q S T z →
      |ε| * lpNorm z ∞ Q < 1 →
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) = ∫ ω, X ω ∂Q)
    {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ mΩ)
    {z : Ω → ℝ} (hzm : StronglyMeasurable[g] z) (hz : MemLp z ∞ Q) (hz0 : Q[z | m] =ᵐ[Q] 0)
    (hcross : ∀ t < T, 𝓕 (t + 1) ≤ m ∨ g ≤ 𝓕 t ∨
      (𝓕 t = m ∧ Q[z • (S (t + 1) - S t) | m] =ᵐ[Q] 0)) :
    Q[z * (Q[X | g] - Q[X | m]) | m] =ᵐ[Q] 0 := by
  have := hQ.isProb
  have hm := hmg.trans hg
  have hzi := hX.mul_of_top_right hz
  have htest : Q[z * X | m] =ᵐ[Q] 0 := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq hm hzi
      (fun _ _ _ ↦ (integrable_zero Ω ℝ Q).integrableOn) (fun A hA _ ↦ ?_)
      stronglyMeasurable_zero.aestronglyMeasurable).symm
    have hAm := hm _ hA
    have hzA := hz.indicator hAm.nullMeasurableSet
    have hzmA := hzm.indicator (hmg _ hA)
    have hz0A : Q[A.indicator z | m] =ᵐ[Q] 0 := by
      refine (condExp_indicator (hz.integrable le_top) hA).trans ?_
      simpa using hz0.indicator
    have hzmean : ∫ ω, A.indicator z ω ∂Q = 0 :=
      (integral_condExp (m := m) hm).symm.trans
        ((integral_congr_ae hz0A).trans (by simp))
    have hxA := integral_mul_eq_zero_of_affine_prices hX hprice
      (hzmA.mono hg).measurable hzA hzmean fun t ht ↦ by
        rcases hcross t ht with hb | ha | ⟨he, hz'⟩
        · exact hQ.condExp_test_increment hmg hg hzmA hzA hz0A ht (Or.inl hb)
        · exact hQ.condExp_test_increment hmg hg hzmA hzA hz0A ht (Or.inr ha)
        · rw [he, show A.indicator z • (S (t + 1) - S t) =
            A.indicator (z • (S (t + 1) - S t)) from
              (A.indicator_smul_left z (S (t + 1) - S t)).symm]
          refine (condExp_indicator
            (((hQ.integrable ht).sub (hQ.integrable ht.le)).smul_of_top_right hz) hA).trans ?_
          simpa using hz'.indicator
    rw [show (fun ω ↦ A.indicator z ω * X ω) = A.indicator (z * X) from
      (A.indicator_smul_left z X).symm, integral_indicator hAm] at hxA
    simpa using hxA.symm
  have hmzero : Q[z * Q[X | m] | m] =ᵐ[Q] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_right stronglyMeasurable_condExp
      (integrable_condExp.mul_of_top_right hz) (hz.integrable le_top)).trans ?_
    simpa using hz0.mul (EventuallyEq.refl _ _)
  have hgmark : Q[z * Q[X | g] | m] =ᵐ[Q] Q[z * X | m] :=
    (condExp_congr_ae (condExp_mul_of_stronglyMeasurable_left hzm hzi hX).symm).trans
      (condExp_condExp_of_le hmg hg)
  rw [mul_sub]
  exact (condExp_sub (integrable_condExp.mul_of_top_right hz)
    (integrable_condExp.mul_of_top_right hz) m).trans (by
      simpa using (hgmark.trans htest).sub hmzero)


private theorem IsEMM.condExp_eq_condExp_of_affine_prices (hQ : IsEMM 𝓕 P S T Q)
    (hX : Integrable X Q)
    (hprice : ∀ (z : Ω → ℝ) (ε : ℝ), IsMartingaleTiltDirection 𝓕 Q S T z →
      |ε| * lpNorm z ∞ Q < 1 →
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) = ∫ ω, X ω ∂Q)
    {m g : MeasurableSpace Ω} (hmg : m ≤ g) (hg : g ≤ mΩ)
    (hsteps : ∀ t < T, 𝓕 (t + 1) ≤ m ∨ g ≤ 𝓕 t) :
    Q[X | g] =ᵐ[Q] Q[X | m] := by
  have := hQ.isProb
  obtain ⟨a, ham, hrep⟩ := exists_measurable_sum_mul_of_condExp_annihilators
    (m₀ := mΩ) (g := g) (μ := Q) hmg hg (u := fun _ : Fin 1 ↦ 1) (y := Q[X | g] - Q[X | m])
    (fun _ ↦ measurable_const)
    (stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono hmg)).measurable
    (fun z hzm hz _ _ hzero ↦ hQ.condExp_mark_sub_condExp_of_affine_prices hX hprice
      hmg hg hzm.stronglyMeasurable hz (by simpa using hzero 0)
      fun t ht ↦ (hsteps t ht).imp_right Or.inl)
  have hrep' : Q[X | g] - Q[X | m] =ᵐ[Q] a 0 := by simpa using hrep
  have ha : Integrable (a 0) Q := (integrable_condExp.sub integrable_condExp).congr hrep'
  have hacond := (condExp_congr_ae hrep').trans (EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable (hmg.trans hg) (ham 0).stronglyMeasurable ha))
  have hzero := (condExp_condExp_sub_condExp (m₀ := mΩ) (μ := Q) hmg hg X).symm.trans hacond
  filter_upwards [hrep'.trans hzero.symm] with ω he
  exact sub_eq_zero.mp he

variable [FiniteDimensional ℝ F]

private theorem IsEMM.exists_replicates_mark_increment (hQ : IsEMM 𝓕 P S T Q)
    (hX : Integrable X Q)
    (hprice : ∀ (z : Ω → ℝ) (ε : ℝ), IsMartingaleTiltDirection 𝓕 Q S T z →
      |ε| * lpNorm z ∞ Q < 1 →
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) = ∫ ω, X ω ∂Q)
    {t : ℕ} (ht : t < T) :
    ∃ φ : Ω → F, StronglyMeasurable[𝓕 t] φ ∧
      Q[X | 𝓕 (t + 1)] - Q[X | 𝓕 t] =ᵐ[Q] fun ω ↦
        ⟪φ ω, S (t + 1) ω - S t ω⟫_ℝ := by
  have := hQ.isProb
  let b := stdOrthonormalBasis ℝ F
  let d := S (t + 1) - S t
  let Y := Q[X | 𝓕 (t + 1)] - Q[X | 𝓕 t]
  let u : Fin (Module.finrank ℝ F + 1) → Ω → ℝ :=
    Fin.cons (1 : Ω → ℝ) fun i ω ↦ ⟪b i, d ω⟫_ℝ
  have hdm : StronglyMeasurable[𝓕 (t + 1)] d :=
    (hQ.adapted ht).sub ((hQ.adapted ht.le).mono (𝓕.mono t.le_succ))
  have hYm : StronglyMeasurable[𝓕 (t + 1)] Y :=
    stronglyMeasurable_condExp.sub (stronglyMeasurable_condExp.mono (𝓕.mono t.le_succ))
  have hYi : Integrable Y Q := integrable_condExp.sub integrable_condExp
  obtain ⟨a, ham, hY⟩ := exists_measurable_sum_mul_of_condExp_annihilators
    (μ := Q) (𝓕.mono t.le_succ) (𝓕.le (t + 1)) (u := u) (y := Y)
    (by
      intro i
      refine Fin.cases measurable_const (fun j ↦ ?_) i
      exact (stronglyMeasurable_const.inner hdm).measurable)
    hYm.measurable
    (fun z hzm hz _ _ hzero ↦ by
      have hz0 : Q[z | 𝓕 t] =ᵐ[Q] 0 := by simpa [u] using hzero 0
      have hzi : Integrable (z • d) Q :=
        ((hQ.integrable ht).sub (hQ.integrable ht.le)).smul_of_top_right hz
      have hco (i : Fin (Module.finrank ℝ F)) :
          (innerSL ℝ (b i)) ∘ Q[z • d | 𝓕 t] =ᵐ[Q] 0 := by
        refine ((innerSL ℝ (b i)).comp_condExp_comm hzi).trans ?_
        have he : (innerSL ℝ (b i)) ∘ (z • d) = z * u i.succ := by
          funext ω
          change ⟪b i, z ω • d ω⟫_ℝ = z ω * ⟪b i, d ω⟫_ℝ
          rw [inner_smul_right]
        rw [he]
        exact hzero i.succ
      have hvec : Q[z • d | 𝓕 t] =ᵐ[Q] 0 := by
        filter_upwards [ae_all_iff.2 hco] with ω hω
        change Q[z • d | 𝓕 t] ω = 0
        rw [← b.sum_repr' (Q[z • d | 𝓕 t] ω)]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        exact zero_smul ℝ (b i) ▸ congrArg (· • b i) (hω i)
      apply hQ.condExp_mark_sub_condExp_of_affine_prices hX hprice (𝓕.mono t.le_succ)
        (𝓕.le (t + 1)) hzm.stronglyMeasurable hz hz0
      intro j hj
      rcases lt_trichotomy j t with hlt | rfl | hgt
      · exact Or.inl (𝓕.mono (Nat.succ_le_of_lt hlt))
      · exact Or.inr (Or.inr ⟨rfl, hvec⟩)
      · exact Or.inr (Or.inl (𝓕.mono (Nat.succ_le_of_lt hgt))))
  let φ : Ω → F := fun ω ↦ ∑ i, a i.succ ω • b i
  have hφ : StronglyMeasurable[𝓕 t] φ :=
    Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
      (ham i.succ).stronglyMeasurable.smul stronglyMeasurable_const
  have hval : Y =ᵐ[Q] fun ω ↦ a 0 ω + ⟪φ ω, d ω⟫_ℝ := by
    filter_upwards [hY] with ω hω
    change Y ω = _ at hω ⊢
    simpa [φ, u, Fin.sum_univ_succ, sum_inner, real_inner_smul_left] using hω
  have hsuc : min (t + 1) T = t + 1 := min_eq_left ht
  have hnow : min t T = t := min_eq_left ht.le
  have hmean := condExp_eq_of_eq_add_martingale_gain hQ.martingale hYi
    (ham 0).stronglyMeasurable hφ (by simpa only [d, Pi.sub_apply, hsuc, hnow] using hval)
  have hzero : a 0 =ᵐ[Q] 0 :=
    hmean.symm.trans (condExp_condExp_sub_condExp (𝓕.mono t.le_succ) (𝓕.le (t + 1)) X)
  exact ⟨φ, hφ, by
    filter_upwards [hval, hzero] with ω hv hz
    simpa [hz, Y, d] using hv⟩

/-- It suffices to test prices against affine changes of a single equivalent
martingale measure integrating the claim. Such changes detect any failure of replication at
the starting measure's expectation. -/
theorem IsEMM.predictablyReplicates_of_affine_prices (hQ : IsEMM 𝓕 P S T Q)
    (hXm : Measurable X) (hX : Integrable X Q)
    (hprice : ∀ (z : Ω → ℝ) (ε : ℝ), IsMartingaleTiltDirection 𝓕 Q S T z →
      |ε| * lpNorm z ∞ Q < 1 →
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) = ∫ ω, X ω ∂Q) :
    PredictablyReplicates 𝓕 P S T X (∫ ω, X ω ∂Q) := by
  classical
  have := hQ.isProb
  have hstart : Q[X | 𝓕 0] =ᵐ[Q] fun _ ↦ ∫ ω, X ω ∂Q := by
    rw [← condExp_bot (μ := Q) X]
    exact hQ.condExp_eq_condExp_of_affine_prices hX hprice bot_le (𝓕.le 0)
      (fun t _ ↦ Or.inr (𝓕.mono (Nat.zero_le t)))
  have hterminal : X =ᵐ[Q] Q[X | 𝓕 T] := by
    exact (EventuallyEq.of_eq
      (condExp_of_stronglyMeasurable (le_rfl : mΩ ≤ mΩ) hXm.stronglyMeasurable hX).symm).trans
      (hQ.condExp_eq_condExp_of_affine_prices hX hprice (𝓕.le T) le_rfl
        (fun t ht ↦ Or.inl (𝓕.mono (Nat.succ_le_of_lt ht))))
  choose a ham hae using fun t : {t // t < T} ↦ hQ.exists_replicates_mark_increment hX hprice t.2
  let φ : ℕ → Ω → F := fun n ↦ if hn : n - 1 < T then a ⟨n - 1, hn⟩ else 0
  have hφ (t : ℕ) (ht : t < T) : φ (t + 1) = a ⟨t, ht⟩ := by simp [φ, ht]
  have htelescope (n : ℕ) (hn : n ≤ T) :
      Q[X | 𝓕 n] =ᵐ[Q] fun ω ↦ (∫ ω, X ω ∂Q) + martingaleTransform φ S n ω := by
    induction n with
    | zero => simpa using hstart
    | succ n ih =>
      have ht : n < T := hn
      filter_upwards [ih ht.le, hae ⟨n, ht⟩] with ω hprev hincr
      change Q[X | 𝓕 (n + 1)] ω - Q[X | 𝓕 n] ω = _ at hincr
      rw [martingaleTransform_succ, Pi.add_apply, hφ n ht]
      linarith
  exact ⟨φ, fun t ht ↦ by rw [hφ t ht]; exact ham ⟨t, ht⟩,
    hQ.ac'.ae_eq (hterminal.trans (htelescope T le_rfl))⟩

/-- **Tehranchi's attainability criterion.** In a finite-horizon, arbitrage-free market with
finitely many traded assets on a probability space, a measurable discounted claim is attainable
from capital `c` if and only if every equivalent martingale measure integrating it prices it at
`c`. The choices of initial and terminal σ-algebra are arbitrary. At `c = 0` this gives the
criterion for pure trading gains. -/
theorem predictablyReplicates_iff_forall_isEMM_integral_eq [MeasurableSpace F] [BorelSpace F]
    [IsProbabilityMeasure P] (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t))
    (hNA : NoArbitrage 𝓕 P S T) (hXm : Measurable X) :
    PredictablyReplicates 𝓕 P S T X c ↔
      ∀ Q, IsEMM 𝓕 P S T Q → Integrable X Q → (∫ ω, X ω ∂Q) = c := by
  constructor
  · rintro ⟨φ, hφ, h⟩ Q hQ hX
    exact hQ.integral_eq_of_predictable_replication hφ hX h
  · intro h
    obtain ⟨Q, hQ, hX⟩ := exists_isEMM_integrable_claim hS hNA hXm
    rw [← h Q hQ hX]
    exact hQ.predictablyReplicates_of_affine_prices hXm hX
      (fun z ε hz hε ↦ by
        have hb := ae_le_lpNorm_exponent_top hz.bounded
        have hR := hQ.affineTilt hz.measurable hb hε hz.centered hz.condExp_smul_increment
        have hRX := (integrable_and_integral_affineTilt hz.measurable hb hε X hX).1
        exact (h _ hR hRX).trans (h Q hQ hX).symm)

/-- At an integrating equivalent martingale measure, a nonreplicable claim has both a lower
and a higher price under other integrating equivalent martingale measures. The two measures
are opposite affine changes of the starting law. -/
theorem IsEMM.exists_price_split_of_not_predictablyReplicates (hQ : IsEMM 𝓕 P S T Q)
    (hXm : Measurable X) (hX : Integrable X Q)
    (h : ¬ PredictablyReplicates 𝓕 P S T X (∫ ω, X ω ∂Q)) :
    ∃ (z : Ω → ℝ) (ε : ℝ),
      IsEMM 𝓕 P S T (MathFinLib.affineTilt Q z ε) ∧
      IsEMM 𝓕 P S T (MathFinLib.affineTilt Q z (-ε)) ∧
      Integrable X (MathFinLib.affineTilt Q z ε) ∧ Integrable X (MathFinLib.affineTilt Q z (-ε)) ∧
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) < (∫ ω, X ω ∂Q) ∧
      (∫ ω, X ω ∂Q) < ∫ ω, X ω ∂MathFinLib.affineTilt Q z (-ε) := by
  by_contra hcontra
  apply h (hQ.predictablyReplicates_of_affine_prices hXm hX ?_)
  intro z ε hz hε
  have hb := ae_le_lpNorm_exponent_top hz.bounded
  have hneg : |-ε| * lpNorm z ∞ Q < 1 := by simpa using hε
  have hp := hQ.affineTilt hz.measurable hb hε hz.centered hz.condExp_smul_increment
  have hm := hQ.affineTilt hz.measurable hb hneg hz.centered hz.condExp_smul_increment
  obtain ⟨hpX, hp'⟩ := integrable_and_integral_affineTilt hz.measurable hb hε X hX
  obtain ⟨hmX, hm'⟩ := integrable_and_integral_affineTilt hz.measurable hb hneg X hX
  have hsum : (∫ ω, X ω ∂MathFinLib.affineTilt Q z ε) +
      (∫ ω, X ω ∂MathFinLib.affineTilt Q z (-ε)) = 2 * (∫ ω, X ω ∂Q) := by
    rw [hp', hm']
    simp only [smul_eq_mul]
    ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hcontra ⟨z, ε, hp, hm, hpX, hmX, hlt, by linarith⟩
  · exact hcontra ⟨z, -ε, hm, by simpa using hp, hmX, by simpa using hpX,
      by linarith, by simpa using hgt⟩

end MathFinLib
