/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.Rates.LiborMarketModel
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovFiltered
public import MathFinLib.Probability.Brownian.Girsanov.GirsanovAdaptedTheta
public import MathFinLib.Probability.Brownian.Wiener.WienerIntegralProcess

/-!
# The LIBOR market model: payment measures

For rate `k` of a LIBOR market model (`LiborMarketData`), the payment measure is the terminal
measure `Q` reweighted by the bond ratio `Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0)`. By Itô's formula for the bond ratio
(`LiborMarketData.log_bondRatio_eq`) this weight is the Doléans exponential of `∫θₖ₊₁ dB` at
`Tₖ₊₁`, so Girsanov's theorem makes `Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds` a Brownian motion of the same
filtration under it.

## Main definitions

* `LiborMarketData.paymentDensity`, `LiborMarketData.paymentMeasure`: the weight and the measure.
* `LiborMarketData.paymentBrownian`: the drift-corrected Brownian motion `Wₖ`.

## Main results

* `LiborMarketData.paymentDensity_ae_eq`: the weight is the Doléans exponential of `∫θₖ₊₁ dB`.
* `LiborMarketData.isFilteredPreBrownian_paymentBrownian`: `Wₖ` is a Brownian motion of the
  filtration under the payment measure (Girsanov).

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR market model, forward measure, Girsanov theorem, Doléans exponential, MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace MathFinLib.Contracts

open FilteredIto.LocalIto FilteredIto.CommonIto FilteredIto.CommonNoise AdaptedDrift
open FilteredIto.CommonContinuous FilteredIto.CommonProcessGeneral FilteredIto.CommonIntegral
open ItoLocalMartingale (nullsAlg)
open ItoIntegralL2 (timeMeasure natFiltration)
open ItoIntegralRiemannBridge (riemannσ)
open WienerIntegralL2 WienerIntegralIto Filter Topology

namespace LiborMarketData

/-! ### The volatility as a Wiener kernel -/

section Kernel

variable {n : ℕ} (d : LiborMarketData n)

/-- The volatility of rate `k` as a function of real time. -/
noncomputable def volFun (k : Fin n) (x : ℝ) : ℝ := d.volClip k x.toNNReal

theorem continuous_volFun (k : Fin n) : Continuous (d.volFun k) :=
  (d.continuous_volClip k).comp continuous_real_toNNReal

instance (t : ℝ≥0) : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) t)) :=
  ⟨by simp⟩

theorem memLp_volFun (k : Fin n) (t : ℝ≥0) :
    MemLp (d.volFun k) 2 (volume.restrict (Ioc (0 : ℝ) t)) := by
  obtain ⟨C, -, hC⟩ := d.exists_abs_volClip_le
  exact MemLp.of_bound (d.continuous_volFun k).aestronglyMeasurable C
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC k _)

/-- The volatility of rate `k` on `(0, t]`, as a kernel of the Wiener integral. -/
noncomputable def volKernel (k : Fin n) (t : ℝ≥0) : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t)) :=
  (d.memLp_volFun k t).toLp _

theorem coeFn_volKernel (k : Fin n) (t : ℝ≥0) :
    ⇑(d.volKernel k t) =ᵐ[volume.restrict (Ioc (0 : ℝ) t)] d.volFun k :=
  (d.memLp_volFun k t).coeFn_toLp

theorem norm_volKernel_sq (k : Fin n) (t : ℝ≥0) :
    ‖d.volKernel k t‖ ^ 2 = ∫ s in Ioc 0 t, d.volClip k s ^ 2 ∂timeMeasure := by
  rw [lp_two_norm_sq, ItoIntegralL2.timeMeasure_Ioc_eq_interval,
    intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_congr_ae ((d.coeFn_volKernel k t).pow_const 2)

theorem kernelRestrict_volKernel (k : Fin n) {s t : ℝ≥0} (hst : s ≤ t) :
    kernelRestrict hst (d.volKernel k t) = d.volKernel k s := by
  refine Lp.ext ?_
  filter_upwards [kernelRestrict_coeFn hst (d.volKernel k t), d.coeFn_volKernel k s,
    ae_mono (volume_restrict_Ioc_mono hst) (d.coeFn_volKernel k t)] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃]

/-- The exponential martingale of a Wiener integral, for a Brownian motion of any filtration:
`E[exp(∫₀ᵗ f dW - ½‖f‖²) | 𝓕 s] = exp(∫₀ˢ f dW - ½‖f|_{(0,s]}‖²)`. -/
theorem condExp_exp_wienerIntegralLp_sub {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 m} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownian W 𝓕 P) {s t : ℝ≥0}
    (hst : s ≤ t) (f : Lp ℝ 2 (volume.restrict (Ioc (0 : ℝ) t))) :
    P[fun ω ↦ Real.exp (wienerIntegralLp W hW.toIsPreBrownianReal t f ω - ‖f‖ ^ 2 / 2) | 𝓕 s]
      =ᵐ[P] fun ω ↦ Real.exp (wienerIntegralLp W hW.toIsPreBrownianReal s (kernelRestrict hst f) ω
        - ‖kernelRestrict hst f‖ ^ 2 / 2) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h := condExp_exp_wienerIntegralLp_filtered hW hst 0 f (-(‖f‖ ^ 2 / 2)) 0 (-1)
  simp only [zero_mul, add_zero, neg_one_mul, sub_neg_eq_add, neg_add_eq_sub,
    neg_sq, one_pow, one_mul] at h
  have he : (∫ x in Ioc (0 : ℝ) s, kernelRestrict hst f x ^ 2) = ∫ x in Ioc (0 : ℝ) s, f x ^ 2 :=
    integral_congr_ae ((kernelRestrict_coeFn hst f).pow_const 2)
  filter_upwards [h] with ω hw
  rw [hw, ← Real.exp_add, lp_two_norm_sq, lp_two_norm_sq, he, integral_sq_Ioc_split hst f]
  congr 1
  ring

/-- Along a subsequence, a sequence converging in measure still converges in measure. -/
private theorem tendstoInMeasure_comp {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (h : TendstoInMeasure μ f atTop g) {ns : ℕ → ℕ}
    (hns : StrictMono ns) : TendstoInMeasure μ (fun i ↦ f (ns i)) atTop g :=
  fun ε hε ↦ (h ε hε).comp hns.tendsto_atTop

end Kernel

variable {n : ℕ} (d : LiborMarketData n)
  {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ} (hB : IsFilteredPreBrownian B 𝓕 Q)

/-- The weight `Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0)` of the payment measure of rate `k`. -/
noncomputable def paymentDensity (k : Fin n) (ω : Ω) : ℝ :=
  d.bondRatio hB ((k : ℕ) + 1) (d.payment k) ω / d.bondRatio hB ((k : ℕ) + 1) 0 ω

/-- The payment measure of rate `k`: the terminal measure reweighted by `paymentDensity`. -/
noncomputable def paymentMeasure (k : Fin n) : Measure Ω :=
  Q.withDensity fun ω ↦ ENNReal.ofReal (d.paymentDensity hB k ω)

/-- `Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds`, the Brownian motion of the payment measure of rate `k`. -/
noncomputable def paymentBrownian (k : Fin n) : ℝ≥0 → Ω → ℝ :=
  BthetaPred B (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (d.payment k)

theorem paymentDensity_pos (k : Fin n) (ω : Ω) : 0 < d.paymentDensity hB k ω :=
  div_pos (d.bondRatio_pos hB _ _ ω) (d.bondRatio_pos hB _ _ ω)

variable (h0 : nullsAlg m Q ≤ 𝓕 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
include h0 hBc

/-- The continuous `L²` Itô integral of a bounded continuous adapted integrand at `T` is the
local integral computed on any longer horizon. -/
private theorem itoIntCont_ae_eq {ψ : ℝ≥0 → Ω → ℝ}
    (hadap : ∀ t, StronglyMeasurable[𝓕 t] (ψ t)) (hcont : ∀ ω, Continuous fun t ↦ ψ t ω)
    {C : ℝ} (hbdd : ∀ t ω, |ψ t ω| ≤ C) {T H : ℝ≥0} (hTH : T ≤ H)
    (hψ : PathwiseSquareIntegrable 𝓕 H ψ) :
    itoIntCont hB hadap hcont hbdd T =ᵐ[Q] localItoMod hB hψ T := by
  have hψT : PathwiseSquareIntegrable 𝓕 T ψ := hψ.mono_horizon hTH
  filter_upwards [localItoMod_eq_of_le_horizon hB hBc hψT hψ hTH,
    localItoMod_eq_continuousMod hB hBc hψT _ (processToLp_coeFn T hadap hcont hbdd),
    itoContinuousMod_modification hB T hBc (processToLp (μ := Q) T hadap hcont hbdd) le_rfl]
    with ω h₁ h₂ h₃
  rw [← h₁ T le_rfl, h₂ T le_rfl, h₃, itoProcessCLM_terminal_eq]
  rfl

/-- **The payment weight is a Doléans exponential.** Almost surely
`Mₖ₊₁(Tₖ₊₁)/Mₖ₊₁(0) = exp(∫₀^{Tₖ₊₁} θₖ₊₁ dB - ½∫₀^{Tₖ₊₁} θₖ₊₁² ds)`, in the form Girsanov's theorem
takes it: the Doléans density `contDoleansExp` of `-θₖ₊₁`. -/
theorem paymentDensity_ae_eq (k : Fin n) {C : ℝ}
    (hbdd : ∀ t ω, |-d.laterVol hB ((k : ℕ) + 1) t ω| ≤ C) :
    d.paymentDensity hB k =ᵐ[Q] contDoleansExp
      (itoIntCont hB (fun t ↦ (d.stronglyAdapted_laterVol hB h0 hBc _ t).neg)
        (fun ω ↦ (d.continuous_laterVol hB _ ω).neg) hbdd (d.payment k))
      (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (d.payment k) := by
  have hθ := d.pathwise_laterVol hB h0 hBc ((k : ℕ) + 1)
  have hneg : PathwiseSquareIntegrable 𝓕 d.horizon
      fun s ω ↦ -1 * d.laterVol hB ((k : ℕ) + 1) s ω := hθ.const_mul (-1)
  have hneg' : PathwiseSquareIntegrable 𝓕 d.horizon
      fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω := by simpa using hneg
  filter_upwards [itoIntCont_ae_eq hB h0 hBc (fun t ↦ (d.stronglyAdapted_laterVol hB h0 hBc _ t).neg)
      (fun ω ↦ (d.continuous_laterVol hB _ ω).neg) hbdd (d.payment_le_horizon k) hneg',
    localItoMod_congr hB hBc hneg hneg' (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by ring),
    localItoMod_const_mul hB hBc (-1) hθ hneg, d.log_bondRatio_eq hB h0 hBc ((k : ℕ) + 1)]
    with ω h₁ h₂ h₃ h₄
  have hT := d.payment_le_horizon k
  rw [contDoleansExp, h₁, h₂ _ hT, h₃ _ hT, paymentDensity, ← Real.exp_log
    (div_pos (d.bondRatio_pos hB _ _ ω) (d.bondRatio_pos hB _ _ ω)), Real.log_div
    (d.bondRatio_pos hB _ _ ω).ne' (d.bondRatio_pos hB _ _ ω).ne', h₄ _ hT]
  congr 1
  simp only [neg_sq]
  ring

/-- **Girsanov for the payment measure.** Under the payment measure of rate `k`,
`Wₖ = B - ∫₀^{·∧Tₖ₊₁} θₖ₊₁ ds` is a Brownian motion of the same filtration. -/
theorem isFilteredPreBrownian_paymentBrownian (k : Fin n) :
    IsFilteredPreBrownian (d.paymentBrownian hB k) 𝓕 (d.paymentMeasure hB k) := by
  obtain ⟨C, hC0, hC⟩ := d.exists_abs_volClip_le
  have hbdd (t : ℝ≥0) (ω : Ω) : |-d.laterVol hB ((k : ℕ) + 1) t ω| ≤ n * C := by
    rw [abs_neg]
    exact d.abs_laterVol_le hB hC0 hC _ t ω
  have hadap (t : ℝ≥0) := (d.stronglyAdapted_laterVol hB h0 hBc ((k : ℕ) + 1) t).neg
  have hcont (ω : Ω) := (d.continuous_laterVol hB ((k : ℕ) + 1) ω).neg
  have hG := Btheta_isFilteredPreBrownian_predictable_of_bdd hB
    (isStronglyPredictable_of_bdd_adapted_cont hadap hcont) hbdd (d.payment k)
  convert hG using 1
  · rfl
  refine withDensity_congr_ae ?_
  filter_upwards [ZTpred_ae_eq_contDoleansExp hB hadap hcont hbdd (d.payment k),
    d.paymentDensity_ae_eq hB h0 hBc k hbdd] with ω h₁ h₂
  rw [h₁, h₂]
  rfl

theorem isProbabilityMeasure_paymentMeasure (k : Fin n) :
    IsProbabilityMeasure (d.paymentMeasure hB k) :=
  (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).isGaussianProcess.isProbabilityMeasure

/-! ### The log rate under the payment measure -/

omit h0 hBc in
private theorem riemannσ_paymentBrownian (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.payment k) (N : ℕ)
    (ω : Ω) :
    riemannσ (B := d.paymentBrownian hB k) (fun s _ ↦ d.volClip k s) t N ω =
      riemannσ (B := B) (fun s _ ↦ d.volClip k s) t N ω + ∑ i ∈ Finset.range N,
        d.volClip k (unifPart t N i) *
          (driftPath (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (unifPart t N (i + 1)) ω -
            driftPath (fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω) (unifPart t N i) ω) := by
  unfold riemannσ
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi := Finset.mem_range.1 hi
  simp only [paymentBrownian, BthetaPred, min_eq_left ((unifPart_le_T hi.le).trans ht),
    min_eq_left ((unifPart_le_T (Nat.succ_le_of_lt hi)).trans ht)]
  ring

/-- **The log rate under the payment measure is Gaussian.** Under the payment measure of rate `k`,
for `t ≤ Tₖ₊₁`, almost surely `Xₖ(t) = ∫₀ᵗ σₖ dWₖ - ½∫₀ᵗ σₖ² ds`, the Wiener integral of the
volatility against `Wₖ`. Both sides are limits of the same Riemann sums: the sums against `B`
converge to `∫σₖ dB` under `Q`, the corrections to `-∫σₖθₖ₊₁ ds` path by path, and the sums against
`Wₖ` to the Wiener integral under the payment measure, which is absolutely continuous. -/
theorem logRate_ae_eq_wiener (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.payment k) :
    d.logRate hB k t =ᵐ[d.paymentMeasure hB k] fun ω ↦
      wienerIntegralLp (d.paymentBrownian hB k)
        (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).toIsPreBrownianReal t
        (d.volKernel k t) ω - 1 / 2 * ∫ s in Ioc 0 t, d.volClip k s ^ 2 ∂timeMeasure := by
  have hW := d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k
  have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
  obtain ⟨C, hC0, hC⟩ := d.exists_abs_volClip_le
  have hP : d.paymentMeasure hB k ≪ Q := withDensity_absolutelyContinuous _ _
  have htH : t ≤ d.horizon := ht.trans (d.payment_le_horizon k)
  have hH : 0 < d.horizon := zero_le.trans_lt ((d.fixing_lt_payment k).trans_le
    (d.payment_le_horizon k))
  set b : ℝ≥0 → Ω → ℝ := fun s ω ↦ -d.laterVol hB ((k : ℕ) + 1) s ω
  have hbc (ω : Ω) : Continuous fun s ↦ b s ω := (d.continuous_laterVol hB _ ω).neg
  have hbb (ω : Ω) (s : ℝ≥0) : |b s ω| ≤ n * C := by
    simp only [b, abs_neg]
    exact d.abs_laterVol_le hB hC0 hC _ s ω
  have hσ : StronglyAdapted 𝓕 fun s (_ : Ω) ↦ d.volClip k s := fun _ ↦ stronglyMeasurable_const
  -- under `Q`: the sums against `B`, along a subsequence
  obtain ⟨ns, hns, hQ⟩ := (tendstoInMeasure_riemannσ_localItoMod hB hBc hσ
    (fun _ ↦ d.continuous_volClip k) (d.pathwise_volClip k) hH htH).exists_seq_tendsto_ae
  -- under the payment measure: the sums against `W` and the Wiener integral
  have hWm (s : ℝ≥0) : Measurable (d.paymentBrownian hB k s) :=
    ((hW.stronglyAdapted s).mono (𝓕.le s)).measurable
  have hWc (ω : Ω) : Continuous fun s ↦ d.paymentBrownian hB k s ω :=
    continuous_BthetaPred (hBc ω) ((integrableOn_Ioc_of_continuous (hbc ω) _))
  have hWn := hW.toIsPreBrownianReal.isFilteredPreBrownian hWm
  have hσn : PathwiseSquareIntegrable (natFiltration hWm) d.horizon
      fun s (_ : Ω) ↦ d.volClip k s :=
    .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ d.continuous_volClip k
  have hRW := tendstoInMeasure_comp (tendstoInMeasure_riemannσ_localItoMod hWn hWc
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ d.continuous_volClip k) hσn hH htH) hns
  obtain ⟨ms, hms, hPW⟩ := hRW.exists_seq_tendsto_ae
  set φ := processToLp (μ := d.paymentMeasure hB k) (ℱ := natFiltration hWm) d.horizon
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ d.continuous_volClip k) (fun t _ ↦ hC k t)
  have hwien : localItoMod hWn hσn t =ᵐ[d.paymentMeasure hB k]
      wienerIntegralLp (d.paymentBrownian hB k) hW.toIsPreBrownianReal t (d.volKernel k t) := by
    filter_upwards [localItoMod_eq_continuousMod hWn hWc hσn φ
        (processToLp_coeFn _ _ _ _),
      itoContinuousMod_modification hWn d.horizon hWc φ htH] with ω h₁ h₂
    rw [h₁ t htH, h₂, itoProcessCLM_eq_wiener_of_det hW.toIsPreBrownianReal hWm htH φ
      (d.volKernel k t) (d.volFun k) (d.coeFn_volKernel k t)]
    filter_upwards [processToLp_coeFn (μ := d.paymentMeasure hB k) (ℱ := natFiltration hWm)
      d.horizon (fun _ ↦ stronglyMeasurable_const) (fun (_ : Ω) ↦ d.continuous_volClip k)
      (fun t _ ↦ hC k t)] with p hp _
    rw [hp]
    simp [volFun, Function.uncurry]
  filter_upwards [hP.ae_le hQ, hPW, hwien, hP.ae_le (d.ae_noise_eq hB h0 hBc k)]
    with ω hq hp hw hn
  -- the limit of the sums against `W`, computed under `Q`
  have hlim : Tendsto (fun i ↦ riemannσ (B := d.paymentBrownian hB k)
      (fun s _ ↦ d.volClip k s) t (ns (ms i)) ω) atTop
      (𝓝 (localItoMod hB (d.pathwise_volClip k) t ω +
        ∫ s in Ioc 0 t, d.volClip k s * b s ω ∂timeMeasure)) := by
    simp_rw [riemannσ_paymentBrownian d hB k ht]
    exact (hq.comp hms.tendsto_atTop).add ((tendsto_sum_mul_driftPath_sub (hbc ω) (hbb ω) t
      (d.continuous_volClip k).continuousOn fun s _ ↦ hC k s).comp
        (hns.comp hms).tendsto_atTop)
  have hu := tendsto_nhds_unique hlim hp
  have hd : driftPath (d.logDrift hB k) t ω = (∫ s in Ioc 0 t, d.volClip k s * b s ω ∂timeMeasure)
      - 1 / 2 * ∫ s in Ioc 0 t, d.volClip k s ^ 2 ∂timeMeasure := by
    have hi₁ : IntegrableOn (fun s ↦ d.volClip k s * b s ω) (Ioc 0 t) timeMeasure :=
      integrableOn_Ioc_of_continuous ((d.continuous_volClip k).mul (hbc ω)) t
    have hi₂ : IntegrableOn (fun s ↦ 1 / 2 * d.volClip k s ^ 2) (Ioc 0 t) timeMeasure :=
      integrableOn_Ioc_of_continuous (continuous_const.mul ((d.continuous_volClip k).pow 2)) t
    rw [driftPath, ← integral_const_mul, ← integral_sub hi₁ hi₂]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    simp only [logDrift, b]
    ring
  rw [← hw, ← hu, d.logRate_eq hB k]
  change d.noise hB k t ω + driftPath (d.logDrift hB k) t ω = _
  rw [hn t htH, hd]
  ring

/-! ### The rates are lognormal martingales of their payment measures -/

/-- **Each rate is lognormal under its payment measure.** For `t ≤ Tₖ₊₁`,
`Lₖ(t) = Lₖ(0) exp(∫₀ᵗ σₖ dWₖ - ½∫₀ᵗ σₖ² ds)` almost surely under the payment measure of rate `k`,
the integral being the Wiener integral of the deterministic volatility. -/
theorem rate_ae_eq (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.payment k) :
    d.rate hB k t =ᵐ[d.paymentMeasure hB k] fun ω ↦ d.rate₀ k * Real.exp
      (wienerIntegralLp (d.paymentBrownian hB k)
        (d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k).toIsPreBrownianReal t
        (d.volKernel k t) ω - ‖d.volKernel k t‖ ^ 2 / 2) := by
  filter_upwards [d.logRate_ae_eq_wiener hB h0 hBc k ht] with ω h
  rw [rate, h, norm_volKernel_sq]
  ring_nf

theorem integrable_rate (k : Fin n) {t : ℝ≥0} (ht : t ≤ d.payment k) :
    Integrable (d.rate hB k t) (d.paymentMeasure hB k) := by
  have hW := d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k
  have := d.isProbabilityMeasure_paymentMeasure hB h0 hBc k
  refine ((((wienerIntegralLp_hasLaw_gaussian hW.toIsPreBrownianReal t
    (d.volKernel k t)).integrable_fun_comp (integrable_exp_mul_gaussianReal 1)).const_mul
      (d.rate₀ k * Real.exp (-(‖d.volKernel k t‖ ^ 2 / 2))))).congr ?_
  filter_upwards [d.rate_ae_eq hB h0 hBc k ht] with ω h
  rw [h, sub_eq_add_neg, Real.exp_add]
  simp only [Function.comp_apply, one_mul]
  ring

/-- **Each rate is a martingale of its payment measure** up to its payment date: for
`s ≤ t ≤ Tₖ₊₁`, `E[Lₖ(t) | 𝓕 s] = Lₖ(s)`. -/
theorem condExp_rate (k : Fin n) {s t : ℝ≥0} (hst : s ≤ t) (ht : t ≤ d.payment k) :
    (d.paymentMeasure hB k)[d.rate hB k t | 𝓕 s] =ᵐ[d.paymentMeasure hB k] d.rate hB k s := by
  have hW := d.isFilteredPreBrownian_paymentBrownian hB h0 hBc k
  refine (condExp_congr_ae (d.rate_ae_eq hB h0 hBc k ht)).trans ?_
  refine (condExp_smul (d.rate₀ k) _ _).trans ?_
  filter_upwards [condExp_exp_wienerIntegralLp_sub hW hst (d.volKernel k t),
    d.rate_ae_eq hB h0 hBc k (hst.trans ht)] with ω h₁ h₂
  rw [Pi.smul_apply, smul_eq_mul, h₁, h₂, d.kernelRestrict_volKernel k hst]

end LiborMarketData

end MathFinLib.Contracts
