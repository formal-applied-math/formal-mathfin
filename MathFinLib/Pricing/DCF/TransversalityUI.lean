/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Pricing.DCF.Transversality
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Transversality under absolutely continuous valuation laws

For nonnegative discounted values, conditional transversality under the first law implies
convergence of the values in probability under that law. For the second valuation law, absolute
continuity and a larger discount denominator transfer convergence in probability. Uniform
integrability then gives convergence in `L¹`. The supermartingale property gives the monotonicity
in the continuation cutoff needed for almost sure conditional transversality.

Within this class, uniform integrability of subjective deflated values is also necessary for
subjective transversality. The converse uses dominated convergence of the nonnegative
continuation expectations at time zero, bounded by the initial deflated value. The transfer
uses the pricing-law transversality condition at time zero, with arbitrary time-zero information.

## Main definitions

The hypotheses use `RiskNeutralTransversality`, Mathlib's `UnifIntegrable` and the library's
periodwise `discountDenom`.

## Main results

* `subjective_transversality_iff_unifIntegrable`: transfer and converse for ordered discounted
  values and a subjective nonnegative supermartingale.
* `subjective_transversality_iff_unifIntegrable_of_ordered_accounts`: the result for positive,
  ordered discount accounts under two valuation laws.
* `infinite_deflated_valuation_of_unifIntegrable`: the infinite-horizon valuation identity
  under the transfer hypotheses and a subjective pricing recursion with nonnegative cashflows.

## References

* [L. Kruschwitz and A. Löffler, *Stochastic Discounted Cash Flow*][KruschwitzLoefflerDCFDraft2026],
  §1.4.4 for conditioning and continuation in DCF.
* [P. Billingsley, *Probability and Measure*][Billingsley1995], §16, for uniform
  integrability and convergence of integrals.

## Tags

transversality, discounted cash flows, uniform integrability, change of measure, supermartingale,
MSC 91G50, MSC 60G44, JEL G32
-/

@[expose] public section

namespace MathFinLib.DCF

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
  {F : Filtration ℕ mΩ} {X Y : ℕ → Ω → ℝ}

private theorem tendstoInMeasure_of_condExp_zero {m₀ : MeasurableSpace Ω} (hm₀ : m₀ ≤ mΩ)
    (hX : ∀ n, Integrable (X n) Q) (hnn : ∀ n, 0 ≤ᵐ[Q] X n)
    (hlim : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ Q[X n | m₀] ω) atTop (𝓝 0)) :
    TendstoInMeasure Q X atTop (0 : Ω → ℝ) := by
  let Z (n : ℕ) (ω : Ω) := min (X n ω) 1
  let G (n : ℕ) (ω : Ω) := min (Q[X n | m₀] ω) 1
  have hZi (n : ℕ) : Integrable (Z n) Q := (hX n).inf (integrable_const 1)
  have hZnn (n : ℕ) : 0 ≤ᵐ[Q] Z n :=
    (hnn n).mono fun _ hx ↦ le_min hx zero_le_one
  have hGnn (n : ℕ) : 0 ≤ᵐ[Q] G n :=
    (condExp_nonneg (m := m₀) (hnn n)).mono fun _ hx ↦ le_min hx zero_le_one
  have hGi (n : ℕ) : Integrable (G n) Q := integrable_condExp.inf (integrable_const 1)
  have hGiLim : Tendsto (fun n ↦ ∫ ω, G n ω ∂Q) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := Q) (F := G) (f := (0 : Ω → ℝ)) (fun _ ↦ 1)
      (fun n ↦ (hGi n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ (hGnn n).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω]; exact min_le_right _ _)
      (hlim.mono fun ω hω ↦ by
        change Tendsto (fun n ↦ min (Q[X n | m₀] ω) 1) atTop (𝓝 0)
        simpa only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using
          hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
  have hZiLim : Tendsto (fun n ↦ ∫ ω, Z n ω ∂Q) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGiLim
    · exact fun n ↦ integral_nonneg_of_ae (hZnn n)
    · intro n
      change (∫ ω, Z n ω ∂Q) ≤ ∫ ω, G n ω ∂Q
      rw [← integral_condExp (m := m₀) hm₀]
      refine integral_mono_ae integrable_condExp (hGi n) ?_
      have ha := condExp_mono (m := m₀) (hZi n) (hX n) (ae_of_all _ fun _ ↦ min_le_left _ _)
      have hb := condExp_mono (m := m₀) (hZi n) (integrable_const 1)
        (ae_of_all _ fun _ ↦ min_le_right _ _)
      rw [condExp_const hm₀] at hb
      filter_upwards [ha, hb] with ω haω hbω
      exact le_min haω hbω
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hd : 0 < min ε (1 : ℝ) := lt_min hε zero_lt_one
  have hU : Tendsto (fun n ↦ (∫ ω, Z n ω ∂Q) / min ε 1) atTop (𝓝 0) := by
    simpa only [zero_div] using hZiLim.div_const (min ε 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ ↦ by positivity)
  intro n
  calc
    _ ≤ Q.real {ω | min ε 1 ≤ Z n ω} := by
      apply ENNReal.toReal_mono (measure_ne_top _ _)
      apply measure_mono_ae
      filter_upwards [hnn n] with ω hω
      intro h
      change ε ≤ ‖X n ω - 0‖ at h
      rw [sub_zero, Real.norm_of_nonneg hω] at h
      exact min_le_min h le_rfl
    _ ≤ _ := (le_div_iff₀ hd).2 (by
      rw [mul_comm]
      exact mul_meas_ge_le_integral_of_nonneg (hZnn n) (hZi n) _)

omit [IsProbabilityMeasure P] in
private theorem eLpNorm_one_eq_ofReal_integral {f : Ω → ℝ} (hi : Integrable f P)
    (hnn : 0 ≤ᵐ[P] f) : eLpNorm f 1 P = ENNReal.ofReal (∫ ω, f ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  exact congrArg ENNReal.ofReal (integral_congr_ae
    (hnn.mono fun ω hω ↦ Real.norm_of_nonneg hω))

private theorem condExp_antitone_of_supermartingale (hY : Supermartingale Y F P) (t : ℕ) :
    ∀ᵐ ω ∂P, Antitone (fun n ↦ P[Y (t + n) | F t] ω) := by
  have h (n : ℕ) :
      P[Y (t + (n + 1)) | F t] ≤ᵐ[P] P[Y (t + n) | F t] := by
    have hs := hY.condExp_ae_le (Nat.add_le_add_left (Nat.le_succ n) t)
    have htower : P[P[Y (t + (n + 1)) | F (t + n)] | F t] =ᵐ[P]
        P[Y (t + (n + 1)) | F t] :=
      condExp_condExp_of_le (F.mono (Nat.le_add_right t n)) (F.le (t + n))
    exact htower.symm.le.trans (condExp_mono integrable_condExp (hY.integrable _) hs)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact antitone_nat_of_succ_le hω

/-- In the subjective supermartingale class, uniform integrability is equivalent to
subjective conditional transversality whenever the nonnegative values admit a dominating
risk-neutral sequence with conditional transversality. The subjective law need only be
absolutely continuous with respect to the risk-neutral law. -/
theorem subjective_transversality_iff_unifIntegrable
    (hPQ : P ≪ Q) (hX : ∀ n, Integrable (X n) Q) (hY : Supermartingale Y F P)
    (hord : ∀ n, ∀ᵐ ω ∂Q, 0 ≤ Y n ω ∧ Y n ω ≤ X n ω)
    (hTV : RiskNeutralTransversality Q F 1 X) :
    RiskNeutralTransversality P F 1 Y ↔ UnifIntegrable Y 1 P := by
  have hYnn (n : ℕ) : 0 ≤ᵐ[P] Y n := hPQ.ae_le ((hord n).mono fun _ h ↦ h.1)
  constructor
  · intro hP
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ P[Y n | F 0] ω) atTop (𝓝 0) := by
      simpa [RiskNeutralTransversality] using hP 0
    have hcond (n : ℕ) : ∀ᵐ ω ∂P, ‖P[Y n | F 0] ω‖ ≤ Y 0 ω := by
      filter_upwards [condExp_nonneg (m := F 0) (hYnn n), hY.condExp_ae_le (Nat.zero_le n)]
        with ω hn hb
      rw [Real.norm_of_nonneg hn]
      exact hb
    have hI : Tendsto (fun n ↦ ∫ ω, P[Y n | F 0] ω ∂P) atTop (𝓝 0) := by
      simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
        (f := (0 : Ω → ℝ)) (Y 0) (fun _ ↦ integrable_condExp.aestronglyMeasurable)
        (hY.integrable 0) hcond hlim
    have hI' := hI.congr fun n ↦ integral_condExp (m := F 0) (F.le 0)
    have hL : Tendsto (fun n ↦ eLpNorm (Y n) 1 P) atTop (𝓝 0) := by
      simp_rw [fun n ↦ eLpNorm_one_eq_ofReal_integral (hY.integrable n) (hYnn n)]
      have hc := (ENNReal.continuous_ofReal.tendsto 0).comp hI'
      rw [ENNReal.ofReal_zero] at hc
      exact hc.congr (fun _ ↦ rfl)
    exact unifIntegrable_of_tendsto_Lp_zero le_rfl ENNReal.one_ne_top
      (fun n ↦ (memLp_one_iff_integrable).2 (hY.integrable n)) hL
  · intro hUI
    have hx : TendstoInMeasure Q X atTop (0 : Ω → ℝ) :=
      tendstoInMeasure_of_condExp_zero (F.le 0) hX
        (fun n ↦ (hord n).mono fun _ h ↦ h.1.trans h.2)
        (by simpa [RiskNeutralTransversality] using hTV 0)
    have hy : TendstoInMeasure P Y atTop (0 : Ω → ℝ) := by
      refine (exists_seq_tendstoInMeasure_atTop_iff
        (fun n ↦ (hY.integrable n).aestronglyMeasurable)).2 fun u hu ↦ ?_
      obtain ⟨v, hv, hl⟩ := (hx.comp hu.tendsto_atTop).exists_seq_tendsto_ae
      refine ⟨v, hv, ?_⟩
      filter_upwards [hPQ.ae_le hl, hPQ.ae_le (ae_all_iff.2 hord)] with ω hω ho
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hω
        (fun n ↦ (ho (u (v n))).1) (fun n ↦ (ho (u (v n))).2)
    have hL : Tendsto (fun n ↦ eLpNorm (Y n) 1 P) atTop (𝓝 0) := by
      simpa only [sub_zero] using
        tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
          (fun n ↦ (hY.integrable n).aestronglyMeasurable)
          ((memLp_one_iff_integrable).2 (integrable_zero Ω ℝ P)) hUI hy
    intro t
    have hh : TendstoInMeasure P (fun n : ℕ ↦ P[Y (t + n) | F t]) atTop (0 : Ω → ℝ) := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (one_ne_zero : (1 : ℝ≥0∞) ≠ 0)
      simp only [sub_zero]
      have hLt : Tendsto (fun n : ℕ ↦ eLpNorm (Y (t + n)) 1 P) atTop (𝓝 0) := by
        simpa only [Nat.add_comm] using (tendsto_add_atTop_iff_nat t).2 hL
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hLt
        (fun _ ↦ zero_le) fun n ↦ ?_
      exact eLpNorm_condExp_le_eLpNorm (Y (t + n)) le_rfl
    obtain ⟨ns, hns, hs⟩ := hh.exists_seq_tendsto_ae
    have hnn : ∀ᵐ ω ∂P, ∀ n : ℕ, 0 ≤ P[Y (t + n) | F t] ω :=
      ae_all_iff.2 fun n ↦ condExp_nonneg (hYnn (t + n))
    filter_upwards [hs, condExp_antitone_of_supermartingale hY t, hnn] with ω hω ha hn
    have hlim := tendsto_atTop_ciInf ha ⟨0, by rintro _ ⟨n, rfl⟩; exact hn n⟩
    simp only [Pi.zero_apply] at hω
    have hinf := tendsto_nhds_unique (hlim.comp hns.tendsto_atTop) hω
    simpa only [Pi.one_apply, div_one, hinf] using hlim

/-- If the subjective discount account is at least the risk-neutral account and both
are positive, a nonnegative firm value gives the required ordering of the deflated
processes. The subjective deflated value is required to be a supermartingale. -/
theorem subjective_transversality_iff_unifIntegrable_of_ordered_accounts
    {B K V : ℕ → Ω → ℝ} (hPQ : P ≪ Q)
    (hB : ∀ n, ∀ᵐ ω ∂Q, 0 < B n ω ∧ B n ω ≤ K n ω ∧ 0 ≤ V n ω)
    (hQ : ∀ n, Integrable (fun ω ↦ V n ω / B n ω) Q)
    (hP : Supermartingale (fun n ω ↦ V n ω / K n ω) F P)
    (hTV : RiskNeutralTransversality Q F B V) :
    RiskNeutralTransversality P F K V ↔
      UnifIntegrable (fun n ω ↦ V n ω / K n ω) 1 P := by
  have horder (n : ℕ) : ∀ᵐ ω ∂Q, 0 ≤ V n ω / K n ω ∧ V n ω / K n ω ≤ V n ω / B n ω :=
    (hB n).mono fun ω ⟨hpos, hle, hnon⟩ ↦
      ⟨div_nonneg hnon (hpos.le.trans hle), div_le_div_of_nonneg_left hnon hpos hle⟩
  have h := subjective_transversality_iff_unifIntegrable hPQ hQ hP horder
    (by simpa [RiskNeutralTransversality] using hTV)
  simpa [RiskNeutralTransversality] using h

/-- Positive gross risk-free rates and nonnegative periodwise risk premia imply the
account ordering, even with stochastic rates. The relevant integrability is that of the
subjective deflated process. -/
theorem subjective_transversality_iff_unifIntegrable_of_ordered_rates
    {r k V : ℕ → Ω → ℝ} (hPQ : P ≪ Q)
    (hr : ∀ᵐ ω ∂Q, ∀ n, 0 < 1 + r n ω)
    (hk : ∀ᵐ ω ∂Q, ∀ n, r n ω ≤ k n ω)
    (hV : ∀ n, ∀ᵐ ω ∂Q, 0 ≤ V n ω)
    (hQ : ∀ n, Integrable (fun ω ↦ V n ω / discountDenom (fun j ↦ r j ω) 0 n) Q)
    (hP : Supermartingale (fun n ω ↦ V n ω / discountDenom (fun j ↦ k j ω) 0 n) F P)
    (hTV : RiskNeutralTransversality Q F (fun n ω ↦ discountDenom (fun j ↦ r j ω) 0 n) V) :
    RiskNeutralTransversality P F (fun n ω ↦ discountDenom (fun j ↦ k j ω) 0 n) V ↔
      UnifIntegrable (fun n ω ↦ V n ω / discountDenom (fun j ↦ k j ω) 0 n) 1 P := by
  refine subjective_transversality_iff_unifIntegrable_of_ordered_accounts hPQ ?_ hQ hP hTV
  intro n
  filter_upwards [hr, hk, hV n] with ω hρω hkω hvω
  have h (i : ℕ) : 0 < discountDenom (fun j ↦ r j ω) 0 i ∧
      discountDenom (fun j ↦ r j ω) 0 i ≤ discountDenom (fun j ↦ k j ω) 0 i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [discountDenom_succ _ (Nat.zero_le i), discountDenom_succ _ (Nat.zero_le i)]
      exact ⟨mul_pos ih.1 (hρω i), mul_le_mul ih.2 (by linarith [hkω i])
        (hρω i).le (ih.1.le.trans ih.2)⟩
  exact ⟨(h n).1, (h n).2, hvω⟩

/-- With nonnegative deflated payouts, the subjective pricing recursion gives the
supermartingale required for transfer. With uniform integrability, the chronological
conditional sums of deflated payouts converge to the current deflated firm value. -/
theorem infinite_deflated_valuation_of_unifIntegrable
    {B K C V : ℕ → Ω → ℝ} (hPQ : P ≪ Q)
    (hB : ∀ n, ∀ᵐ ω ∂Q, 0 < B n ω ∧ B n ω ≤ K n ω ∧ 0 ≤ V n ω)
    (hQ : ∀ n, Integrable (fun ω ↦ V n ω / B n ω) Q)
    (hP : ∀ n, Integrable (fun ω ↦ V n ω / K n ω) P)
    (hAdapted : StronglyAdapted F fun n ω ↦ V n ω / K n ω)
    (hCi : ∀ n, Integrable (fun ω ↦ C (n + 1) ω / K (n + 1) ω) P)
    (hCnn : ∀ n, ∀ᵐ ω ∂P, 0 ≤ C (n + 1) ω / K (n + 1) ω)
    (hStep : ∀ n, (fun ω ↦ V n ω / K n ω) =ᵐ[P]
      P[(fun ω ↦ C (n + 1) ω / K (n + 1) ω) +
        (fun ω ↦ V (n + 1) ω / K (n + 1) ω) | F n])
    (hTV : RiskNeutralTransversality Q F B V)
    (hUI : UnifIntegrable (fun n ω ↦ V n ω / K n ω) 1 P) (t : ℕ) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ ∑ s ∈ Finset.Ioc t (t + n),
      P[(fun x ↦ C s x / K s x) | F t] ω) atTop (𝓝 (V t ω / K t ω)) := by
  have hSuper : Supermartingale (fun n ω ↦ V n ω / K n ω) F P := by
    apply supermartingale_nat hAdapted hP
    intro n
    filter_upwards [hStep n, condExp_add (hCi n) (hP (n + 1)) (F n),
      condExp_nonneg (m := F n) (hCnn n)] with ω hω hsum hnon
    rw [hω, hsum]
    exact le_add_of_nonneg_left hnon
  have hPt := (subjective_transversality_iff_unifIntegrable_of_ordered_accounts
    hPQ hB hQ hSuper hTV).2 hUI
  exact riskNeutral_infinite_valuation t hCi hP (hAdapted t).measurable hStep hPt

end MathFinLib.DCF
