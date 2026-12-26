/-
Copyright (c) 2026 Huishu Xue. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Huishu Xue
-/
module

public import MathFinLib.Models.Rates.LiborMartingale
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaScalar
public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoLinear
public import MathFinLib.Probability.Brownian.Ito.Filtered.ItoHorizon

/-!
# The LIBOR market model: rates and bond ratios

The rates of a LIBOR market model on a tenor grid `T₀ < T₁ < ⋯ < Tₙ`, built under the terminal
forward measure from one Brownian motion `B`. Rate `k` fixes at `Tₖ` and is paid at `Tₖ₊₁`. Its
logarithm is `Xₖ = ∫σₖ dB + ∫βₖ ds` with the deterministic volatility `σₖ(t)` and the log drift

  `βₖ = -σₖ²/2 - σₖ ∑_{j>k} σⱼ φⱼ(Xⱼ)`,   `φⱼ(x) = δⱼLⱼ(0)eˣ / (1 + δⱼLⱼ(0)eˣ)`.

The drift depends only on the later rates, so the rates are built by backward induction from the
last one, each as an explicit integral. The share `φⱼ` lies in `(0, 1)` and is `1/4`-Lipschitz,
and the log drift is bounded. The volatilities are frozen after `Tₙ`, so every identity below is
stated up to `Tₙ`.

## Main definitions

* `pathVersion`: a version of an almost surely continuous process with every path continuous.
* `LiborMarketData`: tenor dates, accruals, initial rates and continuous deterministic volatilities.
* `LiborMarketData.logRate`, `LiborMarketData.rate`: the log rates and the rates.
* `LiborMarketData.laterVol`: `θᵢ = ∑_{j≥i} σⱼφⱼ(Xⱼ)`, the volatility of `log Mᵢ`.
* `LiborMarketData.bondRatio`: `Mᵢ = ∏_{j≥i}(1 + δⱼLⱼ)`, the ratio `P(t,Tᵢ)/P(t,Tₙ)`.

## Main results

* `LiborMarketData.logRate_eq`: `Xₖ = ∫σₖ dB + ∫(-σₖ²/2 - σₖθₖ₊₁) ds`.
* `LiborMarketData.abs_logDrift_le`, `LiborMarketData.lipschitzWith_share`: the log drift is
  bounded, and the share is `1/4`-Lipschitz.
* `LiborMarketData.log_bondRatio_eq`: Itô's formula for the bond ratio,
  `log Mᵢ(t) = log Mᵢ(0) + ∫₀ᵗ θᵢ dB - ½∫₀ᵗ θᵢ² ds` for `t ≤ Tₙ`.

## References

* [D. Brigo and F. Mercurio, *Interest Rate Models*][BrigoMercurio2006], ch. 6

## Tags

LIBOR market model, BGM model, forward rate, terminal measure, backward induction, Itô formula,
MSC 91G30, JEL E43
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MathFinLib.Contracts

open FilteredIto.LocalIto FilteredIto.CommonIto FilteredIto.CommonNoise AdaptedDrift
open ItoLocalMartingale (nullsAlg)
open ItoIntegralL2 (timeMeasure)

section Version

variable {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω)

/-- A measurable set outside of which `X` is continuous on `[0, H]`. -/
noncomputable def discontSet (X : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) : Set Ω :=
  toMeasurable μ {ω | ¬ ContinuousOn (fun t ↦ X t ω) (Icc 0 H)}

/-- The process `X - X₀` stopped at `H`, set to zero on `discontSet`. Every path is continuous. -/
noncomputable def pathVersion (X : ℝ≥0 → Ω → ℝ) (H : ℝ≥0) (t : ℝ≥0) (ω : Ω) : ℝ :=
  (discontSet μ X H)ᶜ.indicator (fun ω ↦ X (min t H) ω - X 0 ω) ω

variable {μ} {X : ℝ≥0 → Ω → ℝ} {H : ℝ≥0}

theorem continuous_pathVersion (ω : Ω) : Continuous fun t ↦ pathVersion μ X H t ω := by
  by_cases hω : ω ∈ discontSet μ X H
  · simp only [pathVersion, indicator_of_notMem (notMem_compl_iff.mpr hω)]
    exact continuous_const
  · have hc : ContinuousOn (fun t ↦ X t ω) (Icc 0 H) := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    simp only [pathVersion, indicator_of_mem (mem_compl hω)]
    exact (hc.comp_continuous (continuous_id.min continuous_const)
      fun t ↦ ⟨zero_le, min_le_right t H⟩).sub continuous_const

theorem pathVersion_zero (ω : Ω) : pathVersion μ X H 0 ω = 0 := by
  simp [pathVersion, indicator]

theorem measure_discontSet (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 H)) :
    μ (discontSet μ X H) = 0 := by
  rw [discontSet, measure_toMeasurable]
  exact ae_iff.mp hc

theorem ae_pathVersion_eq (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 H)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ H, pathVersion μ X H t ω = X t ω - X 0 ω := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (measure_discontSet hc)] with ω hω t ht
  simp [pathVersion, indicator_of_mem (mem_compl hω), min_eq_left ht]

theorem stronglyAdapted_pathVersion {𝓕 : Filtration ℝ≥0 m} (h0 : nullsAlg m μ ≤ 𝓕 0)
    (hX : StronglyAdapted 𝓕 X) (hc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Icc 0 H)) :
    StronglyAdapted 𝓕 (pathVersion μ X H) := by
  intro t
  have hN : MeasurableSet[𝓕 0] (discontSet μ X H) :=
    h0 _ (MeasurableSpace.measurableSet_generateFrom
      ⟨measurableSet_toMeasurable _ _, measure_discontSet hc⟩)
  exact (((hX _).mono (𝓕.mono (min_le_left t H))).sub ((hX 0).mono (𝓕.mono zero_le))).indicator
    (𝓕.mono zero_le _ hN.compl)

end Version

/-- **The data of a LIBOR market model.** Tenor dates `T₀ < ⋯ < Tₙ`, positive accruals `δₖ`,
positive initial rates `Lₖ(0)` and continuous deterministic volatilities `σₖ(t)`, one for each of
the `n` rates; rate `k` fixes at `Tₖ` and is paid at `Tₖ₊₁`. -/
structure LiborMarketData (n : ℕ) where
  /-- The tenor dates `T₀ < T₁ < ⋯ < Tₙ`. -/
  date : Fin (n + 1) → ℝ≥0
  strictMono_date : StrictMono date
  /-- The accrual `δₖ` of rate `k`. -/
  accrual : Fin n → ℝ
  accrual_pos : ∀ k, 0 < accrual k
  /-- The initial rate `Lₖ(0)`. -/
  rate₀ : Fin n → ℝ
  rate₀_pos : ∀ k, 0 < rate₀ k
  /-- The deterministic volatility `σₖ(t)` of rate `k`. -/
  vol : Fin n → ℝ≥0 → ℝ
  continuous_vol : ∀ k, Continuous (vol k)

namespace LiborMarketData

variable {n : ℕ} (d : LiborMarketData n)

/-- The last tenor date `Tₙ`. -/
def horizon : ℝ≥0 := d.date (Fin.last n)

/-- The fixing date `Tₖ` of rate `k`. -/
def fixing (k : Fin n) : ℝ≥0 := d.date k.castSucc

/-- The payment date `Tₖ₊₁` of rate `k`. -/
def payment (k : Fin n) : ℝ≥0 := d.date k.succ

theorem fixing_lt_payment (k : Fin n) : d.fixing k < d.payment k :=
  d.strictMono_date Fin.castSucc_lt_succ

theorem date_le_horizon (i : Fin (n + 1)) : d.date i ≤ d.horizon :=
  d.strictMono_date.monotone (Fin.le_last i)

theorem payment_le_horizon (k : Fin n) : d.payment k ≤ d.horizon := d.date_le_horizon _

theorem fixing_le_horizon (k : Fin n) : d.fixing k ≤ d.horizon := d.date_le_horizon _

/-- The volatility, frozen after the horizon so that it is bounded. -/
noncomputable def volClip (k : Fin n) (s : ℝ≥0) : ℝ := d.vol k (min s d.horizon)

theorem volClip_of_le {k : Fin n} {s : ℝ≥0} (hs : s ≤ d.horizon) : d.volClip k s = d.vol k s := by
  rw [volClip, min_eq_left hs]

theorem continuous_volClip (k : Fin n) : Continuous (d.volClip k) :=
  (d.continuous_vol k).comp (continuous_id.min continuous_const)

theorem exists_abs_volClip_le : ∃ C, 0 ≤ C ∧ ∀ k s, |d.volClip k s| ≤ C := by
  have h (k : Fin n) : ∃ C, ∀ x ∈ Icc (0 : ℝ≥0) d.horizon, ‖d.vol k x‖ ≤ C :=
    isCompact_Icc.exists_bound_of_continuousOn (d.continuous_vol k).continuousOn
  choose C hC using h
  refine ⟨∑ k, |C k|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun k s ↦ ?_⟩
  refine ((hC k _ ⟨zero_le, min_le_right s _⟩).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun k ↦ |C k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ k)

/-- The weight `δₖLₖ(0)`. -/
def weight (k : Fin n) : ℝ := d.accrual k * d.rate₀ k

theorem weight_pos (k : Fin n) : 0 < d.weight k := mul_pos (d.accrual_pos k) (d.rate₀_pos k)

/-- The share `φₖ(x) = δₖLₖ(0)eˣ / (1 + δₖLₖ(0)eˣ)`: the fraction of the gross return
`1 + δₖLₖ` carried by the rate when `Xₖ = x`. -/
noncomputable def share (k : Fin n) (x : ℝ) : ℝ :=
  d.weight k * Real.exp x / (1 + d.weight k * Real.exp x)

theorem share_pos (k : Fin n) (x : ℝ) : 0 < d.share k x := by
  have := d.weight_pos k
  unfold share
  positivity

theorem share_lt_one (k : Fin n) (x : ℝ) : d.share k x < 1 := by
  have := d.weight_pos k
  rw [share, div_lt_one (by positivity)]
  linarith

theorem abs_share_le_one (k : Fin n) (x : ℝ) : |d.share k x| ≤ 1 := by
  rw [abs_of_pos (d.share_pos k x)]
  exact (d.share_lt_one k x).le

theorem continuous_share (k : Fin n) : Continuous (d.share k) := by
  have := d.weight_pos k
  unfold share
  exact (continuous_const.mul Real.continuous_exp).div
    (continuous_const.add (continuous_const.mul Real.continuous_exp)) fun x ↦ by positivity

theorem hasDerivAt_log_one_add (k : Fin n) (x : ℝ) :
    HasDerivAt (fun z ↦ Real.log (1 + d.weight k * Real.exp z)) (d.share k x) x := by
  have := d.weight_pos k
  have h := ((Real.hasDerivAt_exp x).const_mul (d.weight k)).const_add 1
  convert h.log (by positivity) using 1
  rw [share]

theorem hasDerivAt_share (k : Fin n) (x : ℝ) :
    HasDerivAt (d.share k) (d.share k x * (1 - d.share k x)) x := by
  have := d.weight_pos k
  have h₁ := (Real.hasDerivAt_exp x).const_mul (d.weight k)
  have h₂ := h₁.const_add 1
  convert h₁.div h₂ (by positivity) using 1
  · rfl
  · simp only [share]
    field_simp

/-- **The share is `1/4`-Lipschitz**: its derivative `φ(1 - φ)` is at most `1/4`. -/
theorem lipschitzWith_share (k : Fin n) : LipschitzWith (1 / 4 : ℝ≥0) (d.share k) := by
  refine lipschitzWith_of_nnNorm_deriv_le (fun x ↦ (d.hasDerivAt_share k x).differentiableAt)
    fun x ↦ ?_
  rw [(d.hasDerivAt_share k x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs,
    abs_of_pos (mul_pos (d.share_pos k x) (sub_pos.mpr (d.share_lt_one k x)))]
  push_cast
  nlinarith [sq_nonneg (d.share k x - 1 / 2)]

/-- Downward induction on the rates: a property of every later rate gives it for this one. -/
theorem induction {P : Fin n → Prop} (h : ∀ k, (∀ j, k < j → P j) → P k) (k : Fin n) : P k := by
  induction hk : n - (k : ℕ) using Nat.strong_induction_on generalizing k with
  | _ N ih =>
    refine h k fun j hj ↦ ih (n - j) ?_ j rfl
    have := j.isLt
    have : (k : ℕ) < j := hj
    omega

section Model

variable {Ω : Type*} {m : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]
  {𝓕 : Filtration ℝ≥0 m} {B : ℝ≥0 → Ω → ℝ}

theorem pathwise_volClip (k : Fin n) :
    PathwiseSquareIntegrable 𝓕 d.horizon fun s (_ : Ω) ↦ d.volClip k s :=
  .ofContinuous (fun _ ↦ stronglyMeasurable_const) fun _ ↦ d.continuous_volClip k

variable (hB : IsFilteredPreBrownian B 𝓕 Q)

/-- The noise `∫₀ᵗ σₖ dB` of rate `k` for `t ≤ Tₙ`, in a version with every path continuous
(`ae_noise_eq`). -/
noncomputable def noise (k : Fin n) : ℝ≥0 → Ω → ℝ :=
  pathVersion Q (localItoMod hB (d.pathwise_volClip k)) d.horizon

/-- **The log rates, by backward induction.** `Xₖ = ∫σₖ dB + ∫βₖ ds` with
`βₖ = -σₖ²/2 - σₖ ∑_{j>k} σⱼφⱼ(Xⱼ)`: the drift of rate `k` uses only the later rates. -/
noncomputable def logRate (k : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  d.noise hB k t ω + driftPath (fun s ω ↦ -d.volClip k s ^ 2 / 2 - d.volClip k s *
    ∑ j ∈ (Finset.Ioi k).attach, d.volClip j s * d.share j (logRate j.1 s ω)) t ω
termination_by n - (k : ℕ)
decreasing_by
  have h₁ : k < j.1 := Finset.mem_Ioi.1 j.2
  have h₂ := j.1.isLt
  rw [Fin.lt_def] at h₁
  omega

/-- `θᵢ = ∑_{j ≥ i} σⱼ φⱼ(Xⱼ)`: the volatility of the bond ratio `Mᵢ`. -/
noncomputable def laterVol (i : ℕ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)),
    d.volClip j s * d.share j (d.logRate hB j s ω)

/-- The log drift `βₖ = -σₖ²/2 - σₖθₖ₊₁` of rate `k`. -/
noncomputable def logDrift (k : Fin n) (s : ℝ≥0) (ω : Ω) : ℝ :=
  -d.volClip k s ^ 2 / 2 - d.volClip k s * d.laterVol hB ((k : ℕ) + 1) s ω

theorem logRate_eq (k : Fin n) :
    d.logRate hB k = fun t ω ↦ d.noise hB k t ω + driftPath (d.logDrift hB k) t ω := by
  funext t ω
  rw [logRate]
  congr 2
  funext s ω
  rw [logDrift, laterVol, Finset.sum_attach (Finset.Ioi k)
    (fun j ↦ d.volClip j s * d.share j (d.logRate hB j s ω))]
  congr 3
  ext j
  simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
  omega

/-- The rate `Lₖ = Lₖ(0) e^{Xₖ}`. -/
noncomputable def rate (k : Fin n) (t : ℝ≥0) (ω : Ω) : ℝ :=
  d.rate₀ k * Real.exp (d.logRate hB k t ω)

/-- The bond ratio `Mᵢ = ∏_{j ≥ i}(1 + δⱼLⱼ)`, the price of the bond paying at `Tᵢ` in units of
the bond paying at `Tₙ`. -/
noncomputable def bondRatio (i : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)), (1 + d.accrual j * d.rate hB j t ω)

theorem rate_pos (k : Fin n) (t : ℝ≥0) (ω : Ω) : 0 < d.rate hB k t ω :=
  mul_pos (d.rate₀_pos k) (Real.exp_pos _)

theorem one_add_accrual_mul_rate_pos (k : Fin n) (t : ℝ≥0) (ω : Ω) :
    0 < 1 + d.accrual k * d.rate hB k t ω := by
  have := mul_pos (d.accrual_pos k) (d.rate_pos hB k t ω)
  linarith

theorem bondRatio_pos (i : ℕ) (t : ℝ≥0) (ω : Ω) : 0 < d.bondRatio hB i t ω :=
  Finset.prod_pos fun j _ ↦ d.one_add_accrual_mul_rate_pos hB j t ω

theorem one_add_accrual_mul_rate (k : Fin n) (t : ℝ≥0) (ω : Ω) :
    1 + d.accrual k * d.rate hB k t ω = 1 + d.weight k * Real.exp (d.logRate hB k t ω) := by
  rw [rate, weight, mul_assoc]

theorem filter_le_eq_insert (k : Fin n) :
    Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) ≤ (j : ℕ)) =
      insert k (Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ))) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le h with h | h
    · exact Or.inl (Fin.ext h.symm)
    · exact Or.inr h
  · rintro (rfl | h)
    · exact le_rfl
    · omega

theorem notMem_filter_succ (k : Fin n) :
    k ∉ Finset.univ.filter (fun j : Fin n ↦ (k : ℕ) + 1 ≤ (j : ℕ)) := by
  simp

theorem laterVol_eq (k : Fin n) (s : ℝ≥0) (ω : Ω) :
    d.laterVol hB k s ω =
      d.volClip k s * d.share k (d.logRate hB k s ω) + d.laterVol hB (k + 1) s ω := by
  rw [laterVol, laterVol, filter_le_eq_insert, Finset.sum_insert (notMem_filter_succ k)]

theorem bondRatio_eq (k : Fin n) (t : ℝ≥0) (ω : Ω) :
    d.bondRatio hB k t ω = (1 + d.accrual k * d.rate hB k t ω) * d.bondRatio hB (k + 1) t ω := by
  rw [bondRatio, bondRatio, filter_le_eq_insert, Finset.prod_insert (notMem_filter_succ k)]

private theorem filter_last (i : ℕ) (hi : n ≤ i) :
    Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)) = ∅ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
    not_le]
  exact j.isLt.trans_le hi

theorem laterVol_of_le {i : ℕ} (hi : n ≤ i) : d.laterVol hB i = fun _ _ ↦ 0 := by
  funext s ω
  rw [laterVol, filter_last i hi, Finset.sum_empty]

theorem bondRatio_of_le {i : ℕ} (hi : n ≤ i) : d.bondRatio hB i = fun _ _ ↦ 1 := by
  funext s ω
  rw [bondRatio, filter_last i hi, Finset.prod_empty]

/-! ### Regularity -/

theorem integrableOn_Ioc_of_continuous {f : ℝ≥0 → ℝ} (hf : Continuous f) (t : ℝ≥0) :
    IntegrableOn f (Ioc 0 t) timeMeasure :=
  (hf.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

theorem continuous_noise (k : Fin n) (ω : Ω) : Continuous fun t ↦ d.noise hB k t ω :=
  continuous_pathVersion ω

theorem noise_zero (k : Fin n) (ω : Ω) : d.noise hB k 0 ω = 0 := pathVersion_zero ω

theorem abs_laterVol_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k s, |d.volClip k s| ≤ C) (i : ℕ)
    (s : ℝ≥0) (ω : Ω) : |d.laterVol hB i s ω| ≤ n * C := by
  calc |d.laterVol hB i s ω|
      ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)),
          |d.volClip j s * d.share j (d.logRate hB j s ω)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i ≤ (j : ℕ)), C := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact (mul_le_mul (hC j s) (d.abs_share_le_one j _) (abs_nonneg _) hC0).trans_eq
          (mul_one C)
    _ ≤ ∑ _j : Fin n, C := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ hC0
    _ = n * C := by simp

/-- **The log drift is bounded**, by `C²/2 + nC²` when every volatility is bounded by `C`. -/
theorem abs_logDrift_le {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ k s, |d.volClip k s| ≤ C) (k : Fin n)
    (s : ℝ≥0) (ω : Ω) : |d.logDrift hB k s ω| ≤ C ^ 2 / 2 + C * (n * C) := by
  rw [logDrift]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_div, abs_neg, abs_pow, abs_two]
    gcongr
    exact hC k s
  · rw [abs_mul]
    exact mul_le_mul (hC k s) (d.abs_laterVol_le hB hC0 hC _ s ω) (abs_nonneg _) hC0

theorem continuous_laterVol_of {i : ℕ}
    (h : ∀ j : Fin n, i ≤ (j : ℕ) → ∀ ω, Continuous fun t ↦ d.logRate hB j t ω) (ω : Ω) :
    Continuous fun s ↦ d.laterVol hB i s ω := by
  unfold laterVol
  refine continuous_finsetSum _ fun j hj ↦ (d.continuous_volClip j).mul
    ((d.continuous_share j).comp (h j (Finset.mem_filter.1 hj).2 ω))

theorem continuous_logRate (k : Fin n) (ω : Ω) : Continuous fun t ↦ d.logRate hB k t ω := by
  obtain ⟨C, hC0, hC⟩ := d.exists_abs_volClip_le
  refine induction (P := fun k ↦ ∀ ω, Continuous fun t ↦ d.logRate hB k t ω)
    (fun k ih ω ↦ ?_) k ω
  have hc (ω : Ω) : Continuous fun s ↦ d.logDrift hB k s ω := by
    unfold logDrift
    exact (((d.continuous_volClip k).pow 2).neg.div_const 2).sub ((d.continuous_volClip k).mul
      (d.continuous_laterVol_of hB (fun j hj ↦ ih j (by rw [Fin.lt_def]; omega)) ω))
  rw [logRate_eq]
  exact (d.continuous_noise hB k ω).add
    (continuous_driftPath hc (d.abs_logDrift_le hB hC0 hC k) ω)

theorem continuous_laterVol (i : ℕ) (ω : Ω) : Continuous fun s ↦ d.laterVol hB i s ω :=
  d.continuous_laterVol_of hB (fun j _ ↦ d.continuous_logRate hB j) ω

theorem continuous_logDrift (k : Fin n) (ω : Ω) : Continuous fun s ↦ d.logDrift hB k s ω :=
  (((d.continuous_volClip k).pow 2).neg.div_const 2).sub
    ((d.continuous_volClip k).mul (d.continuous_laterVol hB _ ω))

theorem logRate_zero (k : Fin n) (ω : Ω) : d.logRate hB k 0 ω = 0 := by
  rw [logRate_eq]
  simp [noise_zero, driftPath]

variable (h0 : nullsAlg m Q ≤ 𝓕 0) (hBc : ∀ ω, Continuous fun t ↦ B t ω)
include h0 hBc

theorem stronglyAdapted_noise (k : Fin n) : StronglyAdapted 𝓕 (d.noise hB k) :=
  stronglyAdapted_pathVersion h0 (localItoMod_isStronglyPredictable hB hBc _).stronglyAdapted
    (localItoMod_continuousOn hB hBc _)

omit h0 in
theorem ae_noise_eq (k : Fin n) :
    ∀ᵐ ω ∂Q, ∀ t ≤ d.horizon,
      d.noise hB k t ω = localItoMod hB (d.pathwise_volClip k) t ω := by
  filter_upwards [ae_pathVersion_eq (localItoMod_continuousOn hB hBc (d.pathwise_volClip k)),
    localItoMod_zero_ae hB hBc (d.pathwise_volClip k)] with ω h h0 t ht
  rw [noise, h t ht, h0, Pi.zero_apply, sub_zero]

omit h0 hBc in
theorem stronglyAdapted_laterVol_of {i : ℕ}
    (h : ∀ j : Fin n, i ≤ (j : ℕ) → StronglyAdapted 𝓕 (d.logRate hB j)) :
    StronglyAdapted 𝓕 (d.laterVol hB i) := fun s ↦ by
  unfold laterVol
  exact Finset.stronglyMeasurable_fun_sum _ fun j hj ↦ stronglyMeasurable_const.mul
    ((d.continuous_share j).comp_stronglyMeasurable (h j (Finset.mem_filter.1 hj).2 s))

theorem stronglyAdapted_logRate (k : Fin n) : StronglyAdapted 𝓕 (d.logRate hB k) := by
  refine induction (P := fun k ↦ StronglyAdapted 𝓕 (d.logRate hB k)) (fun k ih ↦ ?_) k
  have ha : StronglyAdapted 𝓕 (d.logDrift hB k) := fun s ↦
    (stronglyMeasurable_const.sub (d.stronglyAdapted_laterVol_of hB
      (fun j hj ↦ ih j (by rw [Fin.lt_def]; omega)) s |>.const_mul _))
  rw [logRate_eq]
  exact fun t ↦ (d.stronglyAdapted_noise hB h0 hBc k t).add
    (stronglyAdapted_driftPath_of_continuous ha (d.continuous_logDrift hB k) t)

theorem stronglyAdapted_laterVol (i : ℕ) : StronglyAdapted 𝓕 (d.laterVol hB i) :=
  d.stronglyAdapted_laterVol_of hB fun j _ ↦ d.stronglyAdapted_logRate hB h0 hBc j

theorem stronglyAdapted_logDrift (k : Fin n) : StronglyAdapted 𝓕 (d.logDrift hB k) := fun s ↦
  (stronglyMeasurable_const.sub ((d.stronglyAdapted_laterVol hB h0 hBc _ s).const_mul _))

theorem pathwise_laterVol (i : ℕ) : PathwiseSquareIntegrable 𝓕 d.horizon (d.laterVol hB i) :=
  .ofContinuous (d.stronglyAdapted_laterVol hB h0 hBc i) (d.continuous_laterVol hB i)

/-! ### Itô's formula for the bond ratios -/

omit h0 in
private theorem localItoMod_eq_zero {T : ℝ≥0} {σ : ℝ≥0 → Ω → ℝ}
    (hσ : PathwiseSquareIntegrable 𝓕 T σ) (h : σ = fun _ _ ↦ 0) :
    ∀ᵐ ω ∂Q, ∀ t ≤ T, localItoMod hB hσ t ω = 0 := by
  have hm : PathwiseSquareIntegrable 𝓕 T fun s ω ↦ 0 * σ s ω := by
    simpa [h] using hσ
  filter_upwards [localItoMod_const_mul hB hBc 0 hσ hm,
    localItoMod_congr hB hBc hm hσ (ae_of_all _ fun ω ↦ ae_of_all _ fun s ↦ by simp [h])]
    with ω h₁ h₂ t ht
  rw [h₂ t ht, h₁ t ht, zero_mul]

/-- **Itô's formula for a bond ratio.** Almost surely, for every `t ≤ Tₙ`,
`log Mᵢ(t) = log Mᵢ(0) + ∫₀ᵗ θᵢ dB - ½∫₀ᵗ θᵢ² ds`: the ratio of the bond paying at `Tᵢ` to the
terminal bond is the stochastic exponential of `∫θᵢ dB`. It follows from the scalar formula for
`log(1 + δₖLₖ)`, one rate at a time; the drift of `Xₖ` is what makes the drifts add up. -/
theorem log_bondRatio_eq (i : ℕ) :
    ∀ᵐ ω ∂Q, ∀ t ≤ d.horizon, Real.log (d.bondRatio hB i t ω) =
      Real.log (d.bondRatio hB i 0 ω) + localItoMod hB (d.pathwise_laterVol hB h0 hBc i) t ω
        - 1 / 2 * ∫ s in Ioc 0 t, d.laterVol hB i s ω ^ 2 ∂timeMeasure := by
  induction hN : n - i using Nat.strong_induction_on generalizing i with
  | _ N ih =>
  rcases le_or_gt n i with hi | hi
  · filter_upwards [localItoMod_eq_zero hB hBc (d.pathwise_laterVol hB h0 hBc i)
      (d.laterVol_of_le hB hi)] with ω hω t ht
    rw [hω t ht]
    simp [d.bondRatio_of_le hB hi, d.laterVol_of_le hB hi]
  set k : Fin n := ⟨i, hi⟩
  have hIH := ih (n - (i + 1)) (by omega) (i + 1) rfl
  -- the scalar formula for `log (1 + w e^{X_k})`
  have hσ : StronglyAdapted 𝓕 fun s (_ : Ω) ↦ d.volClip k s := fun _ ↦ stronglyMeasurable_const
  have hσc : ∀ ω : Ω, Continuous fun s ↦ d.volClip k s := fun _ ↦ d.continuous_volClip k
  set g : ℝ≥0 → Ω → ℝ := fun s ω ↦ d.share k (d.logRate hB k s ω) * d.volClip k s
  have hg : PathwiseSquareIntegrable 𝓕 d.horizon g :=
    .ofContinuous (fun s ↦ ((d.continuous_share k).comp_stronglyMeasurable
      (d.stronglyAdapted_logRate hB h0 hBc k s)).mul stronglyMeasurable_const)
      fun ω ↦ ((d.continuous_share k).comp (d.continuous_logRate hB k ω)).mul
        (d.continuous_volClip k)
  have hX : ∀ᵐ ω ∂Q, ∀ t ≤ d.horizon,
      localState (IsBrownianFamily.singleton hB) (fun _ : Unit ↦ fun _ ↦ (0 : ℝ))
        (fun _ ↦ d.logDrift hB k) (T := d.horizon) (b := fun _ _ s _ ↦ d.volClip k s)
        (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσc) () t ω = d.logRate hB k t ω := by
    filter_upwards [d.ae_noise_eq hB hBc k] with ω hω t ht
    rw [d.logRate_eq hB k]
    simp only [localState, Fintype.sum_unique, zero_add]
    rw [hω t ht, add_comm]
  have hIto := ito_formula_localState_scalar (T := d.horizon) h0 hB hBc (x := fun _ ↦ 0)
    measurable_const (d.stronglyAdapted_logDrift hB h0 hBc k) (d.continuous_logDrift hB k) hσ hσc
    (f := fun _ z ↦ Real.log (1 + d.weight k * Real.exp z)) (f_t := fun _ _ ↦ 0)
    (f_x := fun _ z ↦ d.share k z) (f_xx := fun _ z ↦ d.share k z * (1 - d.share k z)) isOpen_univ
    (HasC12On.of_scalar (fun _ _ ↦ hasDerivAt_const _ _)
      (fun p _ ↦ d.hasDerivAt_log_one_add k p.2)
      (fun p _ ↦ d.hasDerivAt_share k p.2)
      ((continuous_const.add (continuous_const.mul (Real.continuous_exp.comp continuous_snd))).log
        fun p ↦ (show 0 < 1 + d.weight k * Real.exp p.2 by
          have := d.weight_pos k; positivity).ne').continuousOn
      continuousOn_const ((d.continuous_share k).comp continuous_snd).continuousOn
      (((d.continuous_share k).mul (continuous_const.sub (d.continuous_share k))).comp
        continuous_snd).continuousOn) hg
  have hIto' := hIto (.of_forall fun _ _ _ ↦ mem_univ _) (by
    filter_upwards [hX] with ω hω s hs
    simp only [g]
    rw [hω s hs])
  have hadd : PathwiseSquareIntegrable 𝓕 d.horizon
      fun s ω ↦ g s ω + d.laterVol hB (i + 1) s ω := hg.add (d.pathwise_laterVol hB h0 hBc _)
  filter_upwards [hIto', hIH, hX, localItoMod_add hB hBc hg (d.pathwise_laterVol hB h0 hBc _) hadd,
    localItoMod_congr hB hBc hadd (d.pathwise_laterVol hB h0 hBc i) (ae_of_all _ fun ω ↦
      ae_of_all _ fun s ↦ by simp only [g]; rw [show d.laterVol hB i s ω = _ from
        d.laterVol_eq hB k s ω]; ring)] with ω h₁ h₂ h₃ h₄ h₅ t ht
  have hA : ∫ s in Ioc 0 t, (0 + d.share k (localState (IsBrownianFamily.singleton hB)
        (fun _ : Unit ↦ fun _ ↦ (0 : ℝ)) (fun _ ↦ d.logDrift hB k) (T := d.horizon)
        (b := fun _ _ s _ ↦ d.volClip k s)
        (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσc) () s ω) * d.logDrift hB k s ω
        + 1 / 2 * (d.share k (localState (IsBrownianFamily.singleton hB)
        (fun _ : Unit ↦ fun _ ↦ (0 : ℝ)) (fun _ ↦ d.logDrift hB k) (T := d.horizon)
        (b := fun _ _ s _ ↦ d.volClip k s)
        (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσc) () s ω) *
          (1 - d.share k (localState (IsBrownianFamily.singleton hB)
        (fun _ : Unit ↦ fun _ ↦ (0 : ℝ)) (fun _ ↦ d.logDrift hB k) (T := d.horizon)
        (b := fun _ _ s _ ↦ d.volClip k s)
        (fun _ _ ↦ PathwiseSquareIntegrable.ofContinuous hσ hσc) () s ω)) * d.volClip k s ^ 2))
        ∂timeMeasure =
      -(1 / 2) * (∫ s in Ioc 0 t, d.laterVol hB i s ω ^ 2 ∂timeMeasure) +
        1 / 2 * ∫ s in Ioc 0 t, d.laterVol hB (i + 1) s ω ^ 2 ∂timeMeasure := by
    have hi₁ : IntegrableOn (fun s ↦ -(1 / 2) * d.laterVol hB i s ω ^ 2) (Ioc 0 t) timeMeasure :=
      integrableOn_Ioc_of_continuous (continuous_const.mul ((d.continuous_laterVol hB i ω).pow 2)) t
    have hi₂ : IntegrableOn (fun s ↦ 1 / 2 * d.laterVol hB (i + 1) s ω ^ 2) (Ioc 0 t)
        timeMeasure :=
      integrableOn_Ioc_of_continuous (continuous_const.mul ((d.continuous_laterVol hB _ ω).pow 2)) t
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hi₁ hi₂]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [h₃ s (hs.2.trans ht), show d.laterVol hB i s ω = _ from d.laterVol_eq hB k s ω, logDrift]
    ring
  have e₁ : d.bondRatio hB i t ω = _ := d.bondRatio_eq hB k t ω
  have e₀ : d.bondRatio hB i 0 ω = _ := d.bondRatio_eq hB k 0 ω
  have h₁' := h₁ t ht
  rw [h₃ t ht, hA] at h₁'
  rw [e₁, e₀, Real.log_mul (d.one_add_accrual_mul_rate_pos hB k t ω).ne'
    (d.bondRatio_pos hB _ t ω).ne', Real.log_mul (d.one_add_accrual_mul_rate_pos hB k 0 ω).ne'
    (d.bondRatio_pos hB _ 0 ω).ne', d.one_add_accrual_mul_rate hB k t ω,
    d.one_add_accrual_mul_rate hB k 0 ω, d.logRate_zero hB k ω, h₅ t ht, h₄ t ht, h₂ t ht]
  linear_combination h₁'

end Model

end LiborMarketData

end MathFinLib.Contracts
