/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.ContinuousSelfFinancing
public import MathFinLib.Probability.Brownian.Ito.Filtered.CommonItoFormula

/-!
# Simple holdings as self-financing continuous-time strategies

A simple strategy buys shares at the start of each trading interval and sells them at its end.
The purchase debits the bank in units of the current numéraire, and the sale credits it in the
same units. Stock and bank positions use predictable intervals that are open on the left.

## Main definitions

* `SimpleStrategy.shares` and `SimpleStrategy.bankUnits` give the two holdings at each date.

## Main results

* `SimpleStrategy.isSelfFinancing` uses the Itô integral of each predictable band and the bank
  rate integral to show that this trade requires only its initial bank units.
* `SimpleStrategy.terminalValue_eq_martingaleTransform` shows that the strategy's final wealth
  in bank units is its initial endowment plus the discrete martingale transform of the sampled
  discounted stock.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.3
* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991]

## Tags

simple strategy, predictable process, self-financing strategy, martingale transform, MSC 91G20,
MSC 60H05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open MathFinLib.FilteredIto MathFinLib.FilteredIto.CommonContinuous
  MathFinLib.FilteredIto.CommonLocality MathFinLib.FilteredIto.CommonPredictable
  MathFinLib.FilteredIto.CommonProcessGeneral MathFinLib.FilteredIto.CommonStopping
open MathFinLib.ItoIntegralL2 (timeMeasure)
open scoped NNReal

namespace MathFinLib.ContinuousMarket.SimpleStrategy

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {M : Market Unit Ω}
  (A : SimpleStrategy M.𝓕 ℝ)

/-- The holding on each `(a,b]` is bought just after `a` and sold just after `b`. -/
noncomputable def shares (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ i : Fin A.N, (afterFactor (A.time i.castSucc) (A.hold i) (t, ω)
    - afterFactor (A.time i.succ) (A.hold i) (t, ω))

/-- In bank units, at each purchase the stock cost is debited and at each sale the
proceeds are credited. The strategy begins with `p` bank units. -/
noncomputable def bankUnits (p : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  p + ∑ i : Fin A.N,
    (afterFactor (A.time i.succ) (fun w ↦ A.hold i w * M.deflated () (A.time i.succ) w) (t, ω)
    - afterFactor (A.time i.castSucc)
      (fun w ↦ A.hold i w * M.deflated () (A.time i.castSucc) w) (t, ω))

private theorem shares_predictable {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t)) :
    IsStronglyPredictable M.𝓕 A.shares := by
  change StronglyMeasurable[M.𝓕.predictable] (fun z : ℝ≥0 × Ω ↦
    ∑ i : Fin A.N, (afterFactor (A.time i.castSucc) (A.hold i) z
      - afterFactor (A.time i.succ) (A.hold i) z))
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    have h := (A.meas i).mono (M.𝓕.mono (A.mono (Fin.castSucc_le_succ i)))
    (measurable_afterFactor hBmeas (A.meas i).measurable).stronglyMeasurable.sub
      (measurable_afterFactor hBmeas h.measurable).stronglyMeasurable

private theorem bankUnits_predictable {B : ℝ≥0 → Ω → ℝ} (hBmeas : ∀ t, Measurable (B t))
    (p : ℝ) : IsStronglyPredictable M.𝓕 (A.bankUnits p) := by
  have hcost (i : Fin A.N) {t : ℝ≥0} (ht : A.time i.castSucc ≤ t) :
      Measurable[M.𝓕 t] (fun w ↦ A.hold i w * M.deflated () t w) :=
    ((A.meas i).mono (M.𝓕.mono ht)).measurable.mul (M.stronglyAdapted_deflated () t).measurable
  change StronglyMeasurable[M.𝓕.predictable] (fun z : ℝ≥0 × Ω ↦ p + ∑ i : Fin A.N,
    (afterFactor (A.time i.succ) (fun w ↦ A.hold i w * M.deflated () (A.time i.succ) w) z
      - afterFactor (A.time i.castSucc)
        (fun w ↦ A.hold i w * M.deflated () (A.time i.castSucc) w) z))
  exact stronglyMeasurable_const.add (Finset.stronglyMeasurable_fun_sum _ fun i _ ↦
    have hb := measurable_afterFactor hBmeas (hcost i (A.mono (Fin.castSucc_le_succ i)))
    hb.stronglyMeasurable.sub
      (measurable_afterFactor hBmeas (hcost i le_rfl)).stronglyMeasurable)

omit mΩ in
private theorem integrate_afterFactor {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 T) timeMeasure) (a : ℝ≥0) (Z : Ω → ℝ) (ω : Ω) :
    IntegrableOn (fun s ↦ afterFactor a Z (s, ω) * f s) (Ioc 0 T) timeMeasure := by
  have h : (fun s ↦ afterFactor a Z (s, ω) * f s) = (Ioi a).indicator (fun s ↦ Z ω * f s) := by
    ext s
    by_cases hs : a < s <;> simp [afterFactor, hs]
  rw [h]
  exact (hf.const_mul (Z ω)).indicator measurableSet_Ioi

omit mΩ in
private theorem integral_afterFactor {f : ℝ≥0 → ℝ} {T : ℝ≥0}
    (hf : IntegrableOn f (Ioc 0 T) timeMeasure) (a : ℝ≥0) (Z : Ω → ℝ) (ω : Ω)
    {t : ℝ≥0} (ht : t ≤ T) :
    (∫ s in Ioc 0 t, afterFactor a Z (s, ω) * f s ∂timeMeasure) =
      Z ω * ((∫ s in Ioc 0 t, f s ∂timeMeasure) - ∫ s in Ioc 0 (min a t), f s ∂timeMeasure) := by
  by_cases hat : a < t
  · have hi : (fun s ↦ afterFactor a Z (s, ω) * f s) =
        (Ioi a).indicator (fun s ↦ Z ω * f s) := by
      ext s
      by_cases hs : a < s <;> simp [afterFactor, hs]
    rw [hi, setIntegral_indicator measurableSet_Ioi,
      show Ioc 0 t ∩ Ioi a = Ioc a t from by ext s; simp [and_comm],
      integral_const_mul, min_eq_left hat.le, CommonIto.setIntegral_Ioc_sub hf hat.le ht]
  · have hat' : t ≤ a := not_lt.mp hat
    rw [min_eq_right hat', sub_self, mul_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [afterFactor, not_lt.mpr (hs.2.trans hat')]

/-- The bank debit at a purchase and credit at a sale are financed at the current prices. -/
private theorem afterFactor_value (M : Market Unit Ω) (Z : Ω → ℝ) (a t : ℝ≥0) (ω : Ω) :
    afterFactor a Z (t, ω) * M.asset () t ω
        - afterFactor a (fun w ↦ Z w * M.deflated () a w) (t, ω) * M.numeraire t ω
      = Z ω * (M.asset () t ω - M.asset () (min a t) ω)
        - Z ω * M.deflated () a ω * (M.numeraire t ω - M.numeraire (min a t) ω) := by
  by_cases ha : a < t
  · have hN : M.deflated () a ω * M.numeraire a ω = M.asset () a ω :=
      div_mul_cancel₀ _ (M.numeraire_pos a ω).ne'
    simp only [afterFactor, ha, ite_true, min_eq_left ha.le]
    linear_combination -(Z ω) * hN
  · simp [afterFactor, ha, min_eq_right (not_lt.mp ha)]

/-- In an Itô market, holding the simple strategy's shares and passing the proceeds of each
rebalance through the bank account gives a self-financing strategy. -/
theorem isSelfFinancing {B : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} [IsProbabilityMeasure M.P]
    (D : ItoMarket M B T) (hT : A.time (Fin.last A.N) ≤ T) (p : ℝ) :
    IsSelfFinancing D A.shares (A.bankUnits p) := by
  let a (i : Fin A.N) := A.time i.castSucc
  let b (i : Fin A.N) := A.time i.succ
  have hab (i : Fin A.N) : a i ≤ b i := A.mono (Fin.castSucc_le_succ i)
  have hbT (i : Fin A.N) : b i ≤ T := (A.mono (Fin.le_last _)).trans hT
  have hm (i : Fin A.N) := (A.meas i).measurable
  obtain ⟨C, hC⟩ := A.bdd
  have hCb (i : Fin A.N) (ω : Ω) : |A.hold i ω| ≤ C := hC i ω
  let φ := D.stockVol_memLp.toLp (Function.uncurry D.stockVol)
  let K (i : Fin A.N) := smulAdapted T (a i) D.driver_measurable (A.hold i) (hm i) C (hCb i)
    (band T (a i) (b i) D.driver_measurable φ)
  have hKae (i : Fin A.N) : ⇑(K i) =ᵐ[trimMeasureT (μ := M.P) T M.𝓕] fun z ↦
      (afterFactor (a i) (A.hold i) z - afterFactor (b i) (A.hold i) z) * D.stockVol z.1 z.2 := by
    filter_upwards [coeFn_smulAdapted_afterFactor T (a i) D.driver_measurable
        (A.hold i) (hm i) C (hCb i) (band T (a i) (b i) D.driver_measurable φ),
      coeFn_band T (a i) (b i) D.driver_measurable φ, D.stockVol_memLp.coeFn_toLp] with z hz hb hv
    simp only [K, hz, hb, φ] at *
    rw [hv]
    by_cases ha : a i < z.1
    · by_cases hb' : b i < z.1 <;> simp [afterFactor, ha, hb', Function.uncurry]
    · have hb' : ¬ b i < z.1 := fun h ↦ ha ((hab i).trans_lt h)
      simp [afterFactor, ha, hb']
  have hsum : ⇑(∑ i : Fin A.N, K i)
      =ᵐ[trimMeasureT (μ := M.P) T M.𝓕]
        Function.uncurry (fun t ω ↦ A.shares t ω * D.stockVol t ω) := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ K, ae_all_iff.2 hKae] with z hz hi
    rw [hz]
    change (∑ i, K i z) = A.shares z.1 z.2 * D.stockVol z.1 z.2
    unfold shares
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ hi i
  have hΔ : MemLp (Function.uncurry fun t ω ↦ A.shares t ω * D.stockVol t ω) 2
      (trimMeasureT (μ := M.P) T M.𝓕) := (memLp_congr_ae hsum).mp (Lp.memLp (∑ i, K i))
  have hLp : hΔ.toLp _ = ∑ i : Fin A.N, K i :=
    Lp.ext (hΔ.coeFn_toLp.trans hsum.symm)
  let X := itoContinuousMod T D.driver_measurable φ
  let Y (i : Fin A.N) (t : ℝ≥0) (ω : Ω) :=
    A.hold i ω * (X (min (b i) t) ω - X (min (a i) t) ω)
  have hY (i : Fin A.N) : ∀ᵐ ω ∂M.P, ContinuousOn (fun t ↦ Y i t ω) (Icc 0 T) := by
    filter_upwards [itoContinuousMod_continuousOn D.driver T D.driver_measurable
      D.driver_continuous φ] with ω hx
    exact continuousOn_const.mul
      (((hx.comp_continuous (continuous_const.min continuous_id)
          fun t ↦ ⟨zero_le, (min_le_left _ t).trans (hbT i)⟩).sub
        (hx.comp_continuous (continuous_const.min continuous_id)
          fun t ↦ ⟨zero_le, (min_le_left _ t).trans ((hab i).trans (hbT i))⟩)).continuousOn)
  have hmod : ∀ᵐ ω ∂M.P, ∀ t ≤ T,
      itoContinuousMod T D.driver_measurable (hΔ.toLp _) t ω = ∑ i : Fin A.N, Y i t ω := by
    refine ae_forall_eq_of_continuousOn T
      (itoContinuousMod_continuousOn D.driver T D.driver_measurable D.driver_continuous _)
      ((ae_all_iff.2 hY).mono fun _ hc ↦ continuousOn_finsetSum _ fun i _ ↦ hc i) fun t ht ↦ ?_
    have htime (i : Fin A.N) :
        (itoProcessCLM D.driver T t (K i) : Ω → ℝ) =ᵐ[M.P] Y i t := by
      filter_upwards [itoProcessCLM_smulAdapted_band D.driver T (a i) (b i) t
          (hab i) (hbT i) ht D.driver_measurable (A.hold i) (hm i) C (hCb i) φ,
        itoContinuousMod_modification D.driver T D.driver_measurable D.driver_continuous φ
          ((min_le_right (b i) t).trans ht),
        itoContinuousMod_modification D.driver T D.driver_measurable D.driver_continuous φ
          ((min_le_right (a i) t).trans ht)] with ω hk hb ha
      change itoProcessCLM D.driver T t (K i) ω =
        A.hold i ω * (X (min (b i) t) ω - X (min (a i) t) ω)
      dsimp only [X]
      rw [hb, ha]
      exact hk
    filter_upwards [itoContinuousMod_modification D.driver T D.driver_measurable
        D.driver_continuous (hΔ.toLp _) ht,
      Lp.coeFn_fun_finsetSum Finset.univ (fun i ↦ itoProcessCLM D.driver T t (K i)),
      ae_all_iff.2 htime] with ω h1 h2 h3
    rw [h1, hLp, map_sum, h2]
    exact Finset.sum_congr rfl fun i _ ↦ h3 i
  have hDr : ∀ᵐ ω ∂M.P,
      IntegrableOn (fun s ↦ A.shares s ω * D.stockDrift s ω) (Ioc 0 T) timeMeasure := by
    filter_upwards [D.stockDrift_integrable] with ω hω
    simp only [shares, Finset.sum_mul, sub_mul]
    exact integrable_finsetSum _ fun i _ ↦
      (integrate_afterFactor hω (a i) (A.hold i) ω).sub
        (integrate_afterFactor hω (b i) (A.hold i) ω)
  let P (t : ℝ≥0) (ω : Ω) := M.deflated () t ω
  let price (i : Fin A.N) (s : ℝ≥0) (ω : Ω) := A.hold i ω * P s ω
  have hBank : ∀ᵐ ω ∂M.P, IntegrableOn (fun s ↦ A.bankUnits p s ω * D.bankRate s ω)
      (Ioc 0 T) timeMeasure := by
    filter_upwards [D.bankRate_integrable] with ω hω
    simp only [bankUnits, add_mul, Finset.sum_mul, sub_mul]
    exact (hω.const_mul p).add (integrable_finsetSum _ fun i _ ↦
      (integrate_afterFactor hω (b i) (price i (b i)) ω).sub
        (integrate_afterFactor hω (a i) (price i (a i)) ω))
  refine ⟨A.shares_predictable D.driver_measurable, A.bankUnits_predictable D.driver_measurable p,
    hDr, hBank, hΔ, ?_⟩
  filter_upwards [hmod, D.asset_eq, D.numeraire_eq, D.stockDrift_integrable, D.bankRate_integrable]
    with ω hI hS hN hDr hBank t ht
  let S (u : ℝ≥0) := M.asset () u ω
  let N (u : ℝ≥0) := M.numeraire u ω
  have hstock : D.stockGain A.shares hΔ t ω =
      ∑ i : Fin A.N, A.hold i ω * (S (min (b i) t) - S (min (a i) t)) := by
    unfold ItoMarket.stockGain
    rw [hI t ht]
    simp only [shares, Finset.sum_mul, sub_mul]
    have hsumDrift (i : Fin A.N) :
        IntegrableOn (fun s ↦ afterFactor (a i) (A.hold i) (s, ω) * D.stockDrift s ω
          - afterFactor (b i) (A.hold i) (s, ω) * D.stockDrift s ω) (Ioc 0 t) timeMeasure :=
      ((integrate_afterFactor hDr (a i) (A.hold i) ω).sub
        (integrate_afterFactor hDr (b i) (A.hold i) ω)).mono_set (Ioc_subset_Ioc_right ht)
    rw [integral_finsetSum _ fun i _ ↦ hsumDrift i,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_sub
      ((integrate_afterFactor hDr (a i) (A.hold i) ω).mono_set (Ioc_subset_Ioc_right ht))
        ((integrate_afterFactor hDr (b i) (A.hold i) ω).mono_set (Ioc_subset_Ioc_right ht)),
      integral_afterFactor hDr (a i) (A.hold i) ω ht,
      integral_afterFactor hDr (b i) (A.hold i) ω ht]
    dsimp only [S, a, b, Y, X]
    rw [hS _ ((min_le_right _ _).trans ht), hS _ ((min_le_right _ _).trans ht)]
    ring
  have hbank : D.bankGain (A.bankUnits p) t ω
      = p * (N t - N 0) + ∑ i : Fin A.N,
        (price i (b i) ω * (N t - N (min (b i) t))
          - price i (a i) ω * (N t - N (min (a i) t))) := by
    unfold ItoMarket.bankGain
    simp only [bankUnits, add_mul, Finset.sum_mul, sub_mul]
    have hcut : Ioc (0 : ℝ≥0) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
    have hBi (i : Fin A.N) (u : ℝ≥0) :=
      (integrate_afterFactor hBank u (price i u) ω).mono_set hcut
    have hterms (i : Fin A.N) : IntegrableOn
        (fun s ↦ afterFactor (b i) (price i (b i)) (s, ω) * D.bankRate s ω
          - afterFactor (a i) (price i (a i)) (s, ω) * D.bankRate s ω) (Ioc 0 t) timeMeasure :=
      (hBi i (b i)).sub (hBi i (a i))
    have hsumBank : IntegrableOn (fun s ↦ ∑ i : Fin A.N,
        (afterFactor (b i) (price i (b i)) (s, ω) * D.bankRate s ω
          - afterFactor (a i) (price i (a i)) (s, ω) * D.bankRate s ω)) (Ioc 0 t) timeMeasure :=
      integrable_finsetSum _ fun i _ ↦ hterms i
    rw [integral_add (IntegrableOn.mono_set (hBank.const_mul p) hcut) hsumBank,
      integral_const_mul, integral_finsetSum _ fun i _ ↦ hterms i]
    congr 1
    · dsimp only [N]
      rw [hN t ht]
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_sub (hBi i (b i)) (hBi i (a i)),
        integral_afterFactor hBank (b i) (price i (b i)) ω ht,
        integral_afterFactor hBank (a i) (price i (a i)) ω ht]
      dsimp only [N]
      rw [hN t ht, hN (min (b i) t) ((min_le_right _ _).trans ht),
        hN (min (a i) t) ((min_le_right _ _).trans ht)]
      ring
  rw [hstock, hbank]
  unfold portfolioValue
  simp only [shares, bankUnits, afterFactor, not_lt.mpr (zero_le (a := A.time _)),
    ite_false, sub_self, Finset.sum_const_zero, zero_mul, add_zero, zero_add]
  have heq : ∑ i : Fin A.N, (
      ((if a i < t then A.hold i ω else 0) - (if b i < t then A.hold i ω else 0)) * S t
      + ((if b i < t then price i (b i) ω else 0)
        - (if a i < t then price i (a i) ω else 0)) * N t)
      = ∑ i : Fin A.N, (A.hold i ω * (S (min (b i) t) - S (min (a i) t)) +
        (price i (b i) ω * (N t - N (min (b i) t))
          - price i (a i) ω * (N t - N (min (a i) t)))) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ := afterFactor_value M (A.hold i) (a i) t ω
    have h₂ := afterFactor_value M (A.hold i) (b i) t ω
    unfold afterFactor at h₁ h₂
    linear_combination h₁ - h₂
  dsimp only [S, N, price, P, a, b] at heq
  simp only [Finset.sum_add_distrib] at heq
  dsimp only [S, N, price, P, a, b]
  simp only [add_mul, Finset.sum_mul]
  linear_combination heq

/-- At the horizon the bank-unit wealth has earned the martingale transform of the sampled
discounted stock, with the initial bank units added. This accounting identity is pathwise. -/
theorem terminalValue_eq_martingaleTransform {T : ℝ≥0}
    (hT : A.time (Fin.last A.N) ≤ T) (p : ℝ) (ω : Ω) :
    portfolioValue M A.shares (A.bankUnits p) T ω / M.numeraire T ω =
      p + martingaleTransform A.toDiscrete (fun n ↦ M.deflated () (A.schedule n)) A.N ω := by
  rw [← A.gains_eq_martingaleTransform]
  have h (i : Fin A.N) : (A.time i.succ ≤ T) := (A.mono (Fin.le_last _)).trans hT
  have hab (i : Fin A.N) := A.mono (Fin.castSucc_le_succ i)
  rw [portfolioValue, add_div, mul_div_assoc, mul_div_cancel_right₀ _ (M.numeraire_pos T ω).ne',
    shares, bankUnits, Finset.sum_mul, add_left_comm, ← Finset.sum_add_distrib]
  rw [SimpleStrategy.gains]
  refine congrArg (fun x ↦ p + x) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [afterFactor, RCLike.inner_apply, conj_trivial, Market.deflated]
  rcases lt_or_eq_of_le (h i) with hb | hb
  · simp [hb, (hab i).trans_lt hb]; ring
  rcases lt_or_eq_of_le (hab i) with ha | ha
  · simp [hb, ha.trans_eq hb]; ring
  · simp [hb, ha]

end MathFinLib.ContinuousMarket.SimpleStrategy
