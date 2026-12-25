/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Models.BlackScholes.DiscreteHedge
public import MathFinLib.Probability.Analysis.Pythagoras

/-!
# The second moment of the discrete Black–Scholes hedge error

The seller's error is the Itô integral of the difference between the continuous
delta and the sampled delta against the discounted stock. Orthogonality of the
time bands and the tilted delta moment bound give a second moment of at most
`σ² S₀² exp(σ² T) · T/n` under the risk-neutral law, including the maturity cell.

## Main results

* `callGridLoss_ae_eq_integral` identifies the integrand as the sum of the cell errors.
* `callCellLossLp_norm_sq_le` controls the energy over an interval by the change
  in the tilted delta second moment.
* `callGridLoss_secondMoment` proves the loss is centered and bounds its second moment.

## References

* [S. E. Shreve, *Stochastic Calculus for Finance II: Continuous-Time Models*][ShreveSCFII], §4.5
* [F. Black and M. Scholes, *The pricing of options and corporate liabilities*][BlackScholes1973]

## Tags

Black–Scholes model, delta hedging, Itô isometry, time discretisation,
hedging error, MSC 60H05, MSC 91G20, JEL G13
-/

@[expose] public section

open MathFinLib.FilteredIto.CommonIntegral (itoIntegralCLMT itoIntegralCLMT_norm)
open MathFinLib.FilteredIto.CommonProcessGeneral (integral_itoIntegralCLMT)

open MeasureTheory ProbabilityTheory Set
open MathFinLib.ItoIntegralL2 (natFiltration timeMeasure_Ioc)
open MathFinLib.FilteredIto.CommonPredictable
open scoped NNReal

namespace MathFinLib.Contracts.BlackScholes

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {B : ℝ≥0 → Ω → ℝ} {S₀ K r σ : ℝ} {s u T : ℝ≥0} {n : ℕ}

/-- The delta of the call along the risk-neutral stock. -/
local notation "δ" => hedgeDelta K r σ T (pathAssets S₀ r σ B ())

/-- The seller's terminal error is the sum of the cell integrals, equivalently one Brownian
integral with the difference between the continuous and the grid delta in the diffusion. -/
theorem callGridLoss_ae_eq_integral (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hn : 0 < n) :
    callGridLoss Q hBm K r σ S₀ T n =ᵐ[Q] ⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T
      (∑ i : Fin n, callCellLossLp hB hBm hBc K r σ S₀ T
        (unifPart T n i) (unifPart T n (i + 1 : ℕ)))) := by
  let a (i : Fin n) := unifPart T n i
  let b (i : Fin n) := unifPart T n (i + 1 : ℕ)
  let F (i : Fin n) := callCellLossLp hB hBm hBc K r σ S₀ T (a i) (b i)
  change callGridLoss Q hBm K r σ S₀ T n =ᵐ[Q] ⇑(itoIntegralCLMT
      (hB.isFilteredPreBrownian hBm) T (∑ i, F i))
  have hcell (i : Fin n) : callCellLoss K r σ S₀ T B (a i) (b i) =ᵐ[Q]
      ⇑(itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T (F i)) :=
    callCellLoss_ae_eq_integral hB hBm hBc hT hS hK hσ
      (unifPart_mono T n (Nat.le_succ _)) (unifPart_le_T i.isLt)
  rw [map_sum]
  filter_upwards [callGridLoss_ae_eq_sum_cells hB hBm hT hn,
    ae_all_iff.2 hcell, Lp.coeFn_fun_finsetSum Finset.univ
      (fun i ↦ itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T (F i))]
    with ω hl hc hi
  exact hl.trans ((Finset.sum_congr rfl fun i _ ↦ hc i).trans hi.symm)

/-- The squared norm on one time band is at most its length times the increase
in the tilted second moment, scaled by the uniform bound on stock-diffusion variance. -/
theorem callCellLossLp_norm_sq_le (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hsu : s ≤ u) (hu : u ≤ T) :
    ‖callCellLossLp hB hBm hBc K r σ S₀ T s u‖ ^ 2
      ≤ (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)) *
        (deltaSecondMoment hB hBm K r σ S₀ T u - deltaSecondMoment hB hBm K r σ S₀ T s) *
          ((u : ℝ) - s) := by
  let F := callCellLossLp hB hBm hBc K r σ S₀ T s u
  let C := (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)) *
    (deltaSecondMoment hB hBm K r σ S₀ T u - deltaSecondMoment hB hBm K r σ S₀ T s)
  change ‖F‖ ^ 2 ≤ C * ((u : ℝ) - s)
  let 𝓕 := natFiltration hBm
  have hF : MemLp (⇑F) 2 ((timeMeasureT T).prod Q) :=
    memLp_of_memLp_trim 𝓕.predictable_le_prod (Lp.memLp F)
  have hfprod : ∀ᵐ t ∂timeMeasureT T, ∀ᵐ ω ∂Q, F (t, ω) =
      (Ioc s u).indicator (fun v ↦ (δ v ω - δ s ω) * (σ * pathAssets S₀ 0 σ B () v ω)) t :=
    Measure.ae_ae_of_ae_prod (ae_eq_of_ae_eq_trim (callCellLossLp_ae_eq hB hBm hBc hsu))
  rw [lp_two_norm_sq]
  have hF2 : StronglyMeasurable[𝓕.predictable] (fun z ↦ F z ^ 2) :=
    (Lp.stronglyMeasurable F).pow 2
  change ∫ z, F z ^ 2 ∂(((timeMeasureT T).prod Q).trim 𝓕.predictable_le_prod) ≤ _
  rw [← integral_trim 𝓕.predictable_le_prod hF2, integral_prod _ hF.integrable_sq]
  calc ∫ t, ∫ ω, F (t, ω) ^ 2 ∂Q ∂timeMeasureT T
      ≤ ∫ t, (Ioc s u).indicator (fun _ ↦ C) t ∂timeMeasureT T := by
        refine integral_mono_ae hF.integrable_sq.integral_prod_left
          ((integrable_const _).indicator measurableSet_Ioc) ?_
        filter_upwards [ae_lt_timeMeasureT T, hfprod] with t ht hft
        have hrew : (∫ ω, F (t, ω) ^ 2 ∂Q) = ∫ ω, ((Ioc s u).indicator
            (fun v ↦ (δ v ω - δ s ω) * (σ * pathAssets S₀ 0 σ B () v ω)) t) ^ 2 ∂Q :=
          integral_congr_ae (hft.mono fun ω h ↦ congrArg (· ^ 2) h)
        rw [hrew]
        by_cases hmem : t ∈ Ioc s u
        · simp only [indicator_of_mem hmem]
          exact (integral_sq_deltaDifference_le hB hBm hS hK hσ hmem.1.le ht).trans
            (by dsimp [C]; gcongr; exact deltaSecondMoment_mono hB hBm hS hK hσ hmem.2 hu)
        · simp [indicator_of_notMem hmem]
    _ = C * ((u : ℝ) - s) := by
      rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_comm,
        measureReal_def, timeMeasureT, Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.2 (Ioc_subset_Ioc zero_le hu), timeMeasure_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.2 (NNReal.coe_le_coe.2 hsu))]

private theorem callCellLossLp_sum_norm_sq (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (K r σ S₀ : ℝ) (T : ℝ≥0) (n : ℕ) :
    let F (i : Fin n) := callCellLossLp hB hBm hBc K r σ S₀ T
      (unifPart T n i) (unifPart T n (i + 1 : ℕ))
    ‖∑ i, F i‖ ^ 2 = ∑ i, ‖F i‖ ^ 2 := by
  intro F
  let ν := trimMeasureT (μ := Q) T (natFiltration hBm)
  let I (i : Fin n) := Ioc (unifPart T n i) (unifPart T n (i + 1 : ℕ))
  have hz (i : Fin n) : ∀ᵐ z ∂ν, z.1 ∉ I i → F i z = 0 :=
    (callCellLossLp_ae_eq (K := K) (S₀ := S₀) (r := r) (σ := σ) (T := T)
      hB hBm hBc (unifPart_mono T n (Nat.le_succ (i : ℕ)))).mono fun z hz hi ↦
        hz.trans (indicator_of_notMem hi _)
  refine norm_sum_sq_of_pairwise_inner_eq_zero Finset.univ F fun i j hij ↦ ?_
  change inner ℝ (F i) (F j) = 0
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz i, hz j] with z hi hj
  by_cases h : z.1 ∈ I i
  · simp [hj fun h' ↦ Set.disjoint_left.1
      ((unifPart_mono T n).pairwise_disjoint_on_Ioc_succ (Fin.val_injective.ne hij)) h h']
  · simp [hi h]

/-- The centered risk-neutral hedging error in bank units has second moment at most
`σ² S₀² exp(σ² T) T/n`. In particular its standard deviation is `O(n⁻¹ᐟ²)`. -/
theorem callGridLoss_secondMoment (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
    (hT : 0 < (T : ℝ)) (hS : 0 < S₀) (hK : 0 < K) (hσ : 0 < σ) (hn : 0 < n) :
    MemLp (callGridLoss Q hBm K r σ S₀ T n) 2 Q ∧
      (∫ ω, callGridLoss Q hBm K r σ S₀ T n ω ∂Q) = 0 ∧
      ∫ ω, callGridLoss Q hBm K r σ S₀ T n ω ^ 2 ∂Q
        ≤ (σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)) * ((T : ℝ) / n) := by
  let a (k : ℕ) := unifPart T n k
  let F (i : Fin n) := callCellLossLp hB hBm hBc K r σ S₀ T
    (s := a i) (u := a (i + 1 : ℕ))
  let D := deltaSecondMoment hB hBm K r σ S₀ T
  let C := σ ^ 2 * S₀ ^ 2 * Real.exp (σ ^ 2 * T)
  let I := itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T (∑ i, F i)
  have he : callGridLoss Q hBm K r σ S₀ T n =ᵐ[Q] ⇑I :=
    callGridLoss_ae_eq_integral hB hBm hBc hT hS hK hσ hn
  refine ⟨(Lp.memLp I).ae_eq he.symm,
    (integral_congr_ae he).trans (integral_itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T _), ?_⟩
  rw [integral_congr_ae (he.mono fun ω hw ↦ congrArg (· ^ 2) hw), ← lp_two_norm_sq I]
  change ‖itoIntegralCLMT (hB.isFilteredPreBrownian hBm) T (∑ i, F i)‖ ^ 2 ≤ C * ((T : ℝ) / n)
  rw [itoIntegralCLMT_norm, callCellLossLp_sum_norm_sq]
  calc
    (∑ i : Fin n, ‖F i‖ ^ 2) ≤ ∑ i : Fin n, C * (D (a (i + 1 : ℕ)) - D (a i)) *
        ((T : ℝ) / n) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← unifPart_succ_sub T n (i : ℕ)]
      exact callCellLossLp_norm_sq_le hB hBm hBc hS hK hσ
        (unifPart_mono T n (Nat.le_succ _)) (unifPart_le_T i.isLt)
    _ = C * (D T - D 0) * ((T : ℝ) / n) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range
        (fun k ↦ D (a (k + 1)) - D (a k))]
      have ht := Finset.sum_range_sub (D ∘ a) n
      rw [show (D ∘ a) n = D T from congrArg D (unifPart_self T hn.ne'),
        show (D ∘ a) 0 = D 0 from congrArg D (unifPart_zero T n)] at ht
      rw [show (∑ i ∈ Finset.range n, (D (a (i + 1)) - D (a i))) = D T - D 0 from ht]
    _ ≤ C * ((T : ℝ) / n) := by
      have hD0 : 0 ≤ D 0 := deltaSecondMoment_nonneg _ _ _ _ _ _ _ _
      have hDT : D T = 1 := by simp [D, deltaSecondMoment]
      have hD : D T - D 0 ≤ 1 := by linarith
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hD (show 0 ≤ C by dsimp [C]; positivity))
        (show 0 ≤ (T : ℝ) / n by positivity)).trans_eq (by rw [mul_one])

end MathFinLib.Contracts.BlackScholes
