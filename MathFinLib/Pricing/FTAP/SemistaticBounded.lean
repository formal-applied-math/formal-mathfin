/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.FTAP.ClaimExtension
public import MathFinLib.Pricing.FTAP.QuotedGains
public import MathFinLib.Pricing.FTAP.Semistatic

/-!
# Bounded semistatic calibration and Fatou superhedging

On a general probability space, a finite family of elementary trades and finitely many
positions in bounded quoted payoffs can be combined in `L∞`. The Fatou completion of
claims dominated by these gains gives a no-free-lunch criterion for an equivalent
calibrated martingale measure. The same completed cone tests whether a cash amount
bounds the valuations of a bounded claim. Taking all Borel digitals imposes the full
terminal law in a two-date market. The completion allows limits of hedges.

## Main definitions

* `terminalIndicatorLp` is the bounded class of a terminal digital payoff.

## Main results

* `quoteCalibrated_nonempty_iff_noFreeLunchWithQuotes` gives the bounded quote test.
* `fatouClosure_sub_const_iff_le_quoteCalibrated` gives upper pricing in the completed cone.
* `calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators` and
  `fatouClosure_sub_const_iff_le_calibrated` impose the whole terminal marginal.

## References

* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994].
* [M. Nutz, J. Wiesel and L. Zhao, *Martingale Schrödinger Bridges and Optimal
  Semistatic Portfolios*][NutzWieselZhao2023], equations (1.2)–(1.3) for terminal calibration.

## Tags

semistatic trading, no free lunch, Fatou closure, calibrated martingale measure, terminal marginal,
MSC 60G44, MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ℕ mΩ}
  {P Q : Measure Ω} [IsProbabilityMeasure P] {S : ℕ → Ω → ℝ} {T : ℕ}
  {H : κ → Lp ℝ ∞ P} {p : κ → ℝ}

omit [IsProbabilityMeasure P] in
private theorem mem_quoteCalibrated_iff_elementaryPrices
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n))
    (hB : ∀ n ≤ T, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ C) (hQ : IsEquivProbMeasure P Q) :
    Q ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T (fun k ω ↦ H k ω) p ↔
      (∀ g ∈ 𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n T)) P,
        (∫ ω, g ω ∂Q) = 0) ∧ ∀ k, (∫ ω, H k ω ∂Q) = p k := by
  have := hQ.isProb
  have hM := martingale_iff_integral_elementaryIncrements_eq_zero
    (X := fun (_ : Unit) n ↦ S (min n T)) (𝓕 := 𝓕) hQ.ac
    (fun _ n ↦ (hS _ (min_le_right _ _)).mono (𝓕.mono (min_le_left _ _)))
    (fun _ _ ↦ hB _ (min_le_right _ _))
  constructor
  · rintro ⟨h, hH⟩
    exact ⟨hM.mp (fun _ ↦ h.martingale), fun k ↦ (hH k).2⟩
  · rintro ⟨h, hH⟩
    exact ⟨⟨hQ, hM.mpr h ()⟩, fun k ↦ ⟨(Lp.memLp (H k)).integrable_of_ac_top hQ.ac, hH k⟩⟩

/-- With bounded discounted prices through the horizon, the lower-cone Fatou test for
elementary trades and static quotes is equivalent to existence of a single equivalent
martingale measure pricing each of the quotes. -/
theorem quoteCalibrated_nonempty_iff_noFreeLunchWithQuotes
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n))
    (hB : ∀ n ≤ T, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ C) :
    (quoteCalibratedMartingaleMeasures 𝓕 P S T (fun k ω ↦ H k ω) p).Nonempty ↔
      NoFreeLunchWithQuotes (𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n T)) P) H p := by
  rw [← exists_equivalent_probability_with_prices_iff]
  constructor
  · rintro ⟨R, hR⟩
    have he := hR.1.toIsEquivProbMeasure
    exact ⟨R, he.isProb, he.ac, he.ac', (mem_quoteCalibrated_iff_elementaryPrices hS hB he).mp hR⟩
  · rintro ⟨R, hR, hRP, hPR, h⟩
    exact ⟨R, (mem_quoteCalibrated_iff_elementaryPrices hS hB ⟨hR, hRP, hPR⟩).mpr h⟩

/-- A cash amount bounds all equivalent calibrated valuations exactly when the net
liability belongs to the Fatou closure of the lower cone of elementary and static gains. -/
theorem fatouClosure_sub_const_iff_le_quoteCalibrated
    (hS : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (S n))
    (hB : ∀ n ≤ T, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ C)
    (hex : (quoteCalibratedMartingaleMeasures 𝓕 P S T (fun k ω ↦ H k ω) p).Nonempty)
    (Y : Lp ℝ ∞ P) (x : ℝ) :
    Lp.FatouClosure {f | ∃ g ∈ Submodule.span ℝ
      (Set.range (fun k ↦ H k - Lp.const ∞ P (p k)) ∪
        𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n T)) P), f ≤ g}
      (Y - Lp.const ∞ P x) ↔
      ∀ R ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T (fun k ω ↦ H k ω) p, (∫ ω, Y ω ∂R) ≤ x := by
  let K := Submodule.span ℝ (Set.range (fun k ↦ H k - Lp.const ∞ P (p k)) ∪
    𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n T)) P)
  have hK {R : Measure Ω} (hR : IsEquivProbMeasure P R) :
      R ∈ quoteCalibratedMartingaleMeasures 𝓕 P S T (fun k ω ↦ H k ω) p ↔
        ∀ g ∈ K, (∫ ω, g ω ∂R) = 0 := by
    have := hR.isProb
    dsimp only [K]
    rw [mem_quoteCalibrated_iff_elementaryPrices hS hB hR,
      integral_zero_on_span_iff hR.ac hR.ac', Set.forall_mem_union, Set.forall_mem_range, and_comm]
    simp only [Lp.integral_sub_Lp_const_of_ac hR.ac, sub_eq_zero]
  obtain ⟨R, hR⟩ := hex
  have he := hR.1.toIsEquivProbMeasure
  rw [fatouClosure_sub_const_iff_le K ⟨R, he.isProb, he.ac, he.ac', (hK he).mp hR⟩]
  exact ⟨fun h R' hR' ↦ h R' hR'.1.isProb hR'.1.ac hR'.1.ac'
      ((hK hR'.1.toIsEquivProbMeasure).mp hR'),
    fun h R' hp hRP hPR hzero ↦ h R' ((hK ⟨hp, hRP, hPR⟩).mpr hzero)⟩

variable {X : Ω → ℝ} {ν : Measure ℝ}

/-- The `L∞(P)` class of the terminal digital. -/
noncomputable def terminalIndicatorLp (P : Measure Ω) [IsFiniteMeasure P] {X : Ω → ℝ}
    (hX : Measurable X) (A : {s : Set ℝ // MeasurableSet s}) : Lp ℝ ∞ P :=
  indicatorConstLp ∞ (hX A.2) (measure_ne_top P _) 1

omit [IsProbabilityMeasure P] in
/-- The bounded class has the digital payoff as its representative almost surely. -/
theorem ae_eq_terminalIndicatorLp [IsFiniteMeasure P] (hX : Measurable X)
    (A : {s : Set ℝ // MeasurableSet s}) :
    terminalIndicatorLp P hX A =ᵐ[P] terminalIndicator X A := by
  classical
  filter_upwards [indicatorConstLp_coeFn (p := ∞) (hμs := measure_ne_top P (X ⁻¹' A.1))
    (hs := hX A.2) (c := (1 : ℝ))] with ω hω
  rw [show terminalIndicatorLp P hX A ω = _ from hω]
  by_cases h : X ω ∈ A.1 <;> simp [terminalIndicator, h]

omit [IsProbabilityMeasure P] in
/-- The bounded representative of every terminal digital also tests the full terminal law. -/
theorem quoteCalibratedMartingaleMeasures_terminalIndicatorLp [IsFiniteMeasure P]
    [IsFiniteMeasure ν] (hS : Measurable (S 1)) :
    quoteCalibratedMartingaleMeasures 𝓕 P S 1 (fun A ω ↦ terminalIndicatorLp P hS A ω)
      (fun A ↦ ν.real A.1) = calibratedMartingaleMeasures 𝓕 P S ν := by
  ext R
  change (_ ∧ _) ↔ (_ ∧ _)
  refine and_congr_right fun hR ↦ ?_
  have := hR.isProb
  have hI (A : {s : Set ℝ // MeasurableSet s}) :
      (∫ ω, terminalIndicatorLp P hS A ω ∂R) = ∫ ω, terminalIndicator (S 1) A ω ∂R :=
    integral_congr_ae (hR.ac.ae_eq (ae_eq_terminalIndicatorLp hS A))
  rw [map_eq_iff_integral_terminalIndicator hS]
  exact ⟨fun h A ↦ (hI A).symm.trans (h A).2, fun h A ↦
    ⟨(Lp.memLp (terminalIndicatorLp P hS A)).integrable_of_ac_top hR.ac, (hI A).trans (h A)⟩⟩

/-- The bounded Fatou no-free-lunch criterion with all Borel terminal digitals
characterizes existence of an equivalent martingale measure with the quoted marginal. -/
theorem calibrated_nonempty_iff_noFreeLunchWithTerminalIndicators [IsFiniteMeasure ν]
    (hS : ∀ n ≤ 1, StronglyMeasurable[𝓕 n] (S n))
    (hB : ∀ n ≤ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ C)
    (h1 : Measurable (S 1)) :
    (calibratedMartingaleMeasures 𝓕 P S ν).Nonempty ↔
      NoFreeLunchWithQuotes (𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n 1)) P)
        (terminalIndicatorLp P h1) (fun A ↦ ν.real A.1) := by
  rw [← quoteCalibratedMartingaleMeasures_terminalIndicatorLp h1]
  exact quoteCalibrated_nonempty_iff_noFreeLunchWithQuotes hS hB

/-- Upper bounds on valuations calibrated to the full terminal law are precisely the
cash amounts that cover the claim in the Fatou-completed lower cone. -/
theorem fatouClosure_sub_const_iff_le_calibrated [IsFiniteMeasure ν]
    (hS : ∀ n ≤ 1, StronglyMeasurable[𝓕 n] (S n))
    (hB : ∀ n ≤ 1, ∃ C : ℝ, ∀ᵐ ω ∂P, ‖S n ω‖ ≤ C)
    (h1 : Measurable (S 1)) (hex : (calibratedMartingaleMeasures 𝓕 P S ν).Nonempty)
    (Y : Lp ℝ ∞ P) (x : ℝ) :
    Lp.FatouClosure {f | ∃ g ∈ Submodule.span ℝ
      (Set.range (fun A ↦ terminalIndicatorLp P h1 A - Lp.const ∞ P (ν.real A.1)) ∪
        𝓕.elementaryIncrements (fun (_ : Unit) n ↦ S (min n 1)) P), f ≤ g}
      (Y - Lp.const ∞ P x) ↔
      ∀ R ∈ calibratedMartingaleMeasures 𝓕 P S ν, (∫ ω, Y ω ∂R) ≤ x := by
  rw [← quoteCalibratedMartingaleMeasures_terminalIndicatorLp h1] at hex ⊢
  exact fatouClosure_sub_const_iff_le_quoteCalibrated hS hB hex Y x

end MathFinLib
