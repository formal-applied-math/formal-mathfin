/-
Copyright (c) 2026 Yang Ye. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yang Ye
-/
module

public import MathFin.Probability.Dependence.GaussianCopula
public import MathFin.Probability.Gaussian.NormalTail
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Limits of the one-factor Gaussian copula in the loading

Four facts about `gaussianFactorCopula` that the base module does not state, each a limit or an
extreme in the loading `ρ`: the copula has no upper tail dependence (`BagariaFIDP`, ch. 18,
Thm 18.4), its distribution function tends to the independence copula as `ρ → 0` and to the
comonotone copula as `ρ → ±1`, a centred equicorrelated Gaussian vector has the one-factor law,
and Li's default times carry the copula (in `MathFin/Models/Credit/LiModel.lean`).

## Main definitions

* (none)

## Main results

* `tendsto_gaussianFactorVec_pair_upperTail`: the joint upper tail of two latent coordinates,
  relative to the single tail, tends to `0` as the common threshold tends to `+∞`.
* `tendsto_gaussianFactorCopula_upperTail`: the upper tail dependence coefficient of the copula
  is `0` (`𝓝[(Ioo 0 1)] 1`-limit of the quadrant ratio over `1 − q`).
* `tendsto_gaussianFactorCopula_real_Iic_zero`: `ρ → 0` gives the independence copula, pointwise
  on the distribution function.
* `tendsto_gaussianFactorCopula_real_Iic_one`, `tendsto_gaussianFactorCopula_real_Iic_neg_one`:
  `ρ → ±1` gives the comonotone copula.
* `law_eq_gaussianFactorVec_of_equicorrelated`: a centred Gaussian law on `Fin n → ℝ` with unit
  variances and pairwise covariances `r ∈ [0, 1]` is the latent law at loading `√r`.

## References

* [S. Bagaria, *Notes on Fixed Income Derivative Pricing*][BagariaFIDP], ch. 18 (Thm 18.4,
  eq. 18.2, Def 18.3)
* [J. C. Hull, *Options, Futures, and Other Derivatives*][Hull], ch. 24, slides 43, 44 and 48
* [D. X. Li, *On Default Correlation: A Copula Function Approach*][Li2000] (the default-time
  reading; the paper itself was not consulted — the construction follows Hull's statement)
* [P. Billingsley, *Probability and Measure*][Billingsley1995], §29

## Tags

Gaussian copula, one-factor model, tail dependence, loading limits, equicorrelation,
comonotone limit, independence limit, MSC 62H05, MSC 60E15, JEL G32
-/
@[expose] public section

namespace MathFin

open MeasureTheory ProbabilityTheory Set Filter Topology

variable {n : ℕ} {ρ : ℝ} {u : Fin n → ℝ}

/-! ### Tail estimates for `Φ` used by the no-upper-tail-dependence proof -/

/-- A one-step lower tail bound: `φ(b+1) ≤ 1 − Φ(b)` for `b ≥ 0`: the density is antitone, so
the unit interval `(b, b+1]` of the tail contributes at least `φ(b+1)`. -/
private lemma gaussianPDFReal_one_add_le_one_sub_Phi {b : ℝ} (hb : 0 ≤ b) :
    gaussianPDFReal 0 1 (b + 1) ≤ 1 - Phi b := by
  have hlen : volume.real (Ioc b (b + 1)) = 1 := by
    simp
  have hge := setIntegral_ge_of_const_le (s := Ioc b (b + 1))
    (c := gaussianPDFReal 0 1 (b + 1)) measurableSet_Ioc
    (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    (fun z hz ↦ gaussianPDFReal_zero_one_le_of_abs_le (by
      rw [abs_of_nonneg (le_trans hb (le_of_lt hz.1)), abs_of_nonneg (by linarith)]
      exact hz.2))
    ((continuous_gaussianPDFReal 0 1).integrableOn_Ioc)
  rw [hlen, one_smul] at hge
  have hbridge : (gaussianReal 0 1).real (Ioc b (b + 1))
      = ∫ z in Ioc b (b + 1), gaussianPDFReal 0 1 z :=
    (setIntegral_gaussianPDFReal_eq_toReal measurableSet_Ioc (0 : ℝ)).symm
  calc gaussianPDFReal 0 1 (b + 1)
      ≤ (gaussianReal 0 1).real (Ioc b (b + 1)) := hge.trans (le_of_eq hbridge.symm)
    _ ≤ (gaussianReal 0 1).real (Ioi b) := measureReal_mono Ioc_subset_Ioi_self
    _ = 1 - Phi b := by rw [measureReal_def, gaussianReal_Ioi_toReal, Phi_neg]

/-! ### The upper-tail quadrant of the Cholesky pair, as a conditional integral -/

/-- **Slice form of the upper-tail quadrant**: for `r² < 1` and threshold `b`, the probability
that both coordinates of the Cholesky pair exceed `b` is the integral, over the second coordinate
beyond `b`, of the probability that the first does:
`P(X > b ∧ Y > b) = ∫_{b}^{∞} Φ((r·y − b)/√(1 − r²)) dγ(y)` — conditioning the first coordinate
on the second. -/
private theorem real_stdNormalPair_survival_quadrant {r : ℝ} (hr2 : r ^ 2 < 1) (b : ℝ) :
    stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
      = ∫ y in Ioi b, Phi ((r * y - b) / √(1 - r ^ 2)) ∂(gaussianReal 0 1) := by
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  set t : Set (ℝ × ℝ) := {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1} with htd
  set A : Set (ℝ × ℝ) := {p : ℝ × ℝ | b < p.1 ∧ b < r * p.1 + √(1 - r ^ 2) * p.2} with hAd
  have hmeas : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const
        ((measurable_fst.const_mul r).add (measurable_snd.const_mul (√(1 - r ^ 2)))))
  have hmeasT : MeasurableSet t :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_const
        ((measurable_snd.const_mul r).add (measurable_fst.const_mul (√(1 - r ^ 2)))))
  have hint1 : stdNormalPair.real t
      = ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair := by
    rw [integral_indicator hmeasT]
    simp
  have hint2 : ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair
      = ∫ x, ∫ y, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y) ∂(gaussianReal 0 1)
          ∂(gaussianReal 0 1) := by
    have hcomm : ∀ z : ℝ × ℝ, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z
        = A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z.swap := by
      intro z
      have hmem : z ∈ t ↔ z.swap ∈ A := by
        rw [htd, hAd]
        simp
      by_cases hz : z ∈ t
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (hmem.1 hz)]
      · rw [Set.indicator_of_notMem hz,
          Set.indicator_of_notMem (fun h : z.swap ∈ A ↦ hz (hmem.1 h))]
    have key : ∫ z, t.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair
        = ∫ z, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) z ∂stdNormalPair := by
      rw [← integral_prod_swap (f := A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)))]
      exact integral_congr_ae (Eventually.of_forall hcomm)
    rw [key, integral_prod (A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)))
      ((integrable_const (1:ℝ)).indicator hmeas)]
  -- the inner integral is the section probability: the fixed coordinate is the second one of the
  -- original event, the section runs over the first
  have hsec : ∀ x : ℝ, ∫ y, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y) ∂(gaussianReal 0 1)
      = if b < x then Phi ((r * x - b) / √(1 - r ^ 2)) else 0 := by
    intro x
    have hpt : ∀ y : ℝ, A.indicator (fun _ : ℝ × ℝ ↦ (1:ℝ)) (x, y)
        = ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator (fun _ : ℝ ↦ (1:ℝ)) y := by
      intro y
      by_cases hy : b < x ∧ b < r * x + √(1 - r ^ 2) * y
      · rw [Set.indicator_of_mem (by rw [hAd]; simpa using hy),
          Set.indicator_of_mem (by simpa using hy)]
      · rw [Set.indicator_of_notMem (by rw [hAd]; simpa using hy),
          Set.indicator_of_notMem (by simpa using hy)]
    by_cases hx : b < x
    · have hset : {y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}
          = Ioi ((b - r * x) / √(1 - r ^ 2)) := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_Ioi]
        constructor
        · rintro ⟨-, h2⟩
          refine (div_lt_iff₀ hσ).2 ?_
          linarith
        · intro h2
          have h3 := (div_lt_iff₀ hσ).1 h2
          exact ⟨hx, by linarith⟩
      have hI : ∫ y, ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator
            (fun _ : ℝ ↦ (1:ℝ)) y ∂(gaussianReal 0 1)
          = Phi ((r * x - b) / √(1 - r ^ 2)) := by
        rw [hset, integral_indicator measurableSet_Ioi]
        simp only [setIntegral_const, smul_eq_mul, mul_one]
        rw [measureReal_def, gaussianReal_Ioi_toReal]
        congr 1
        ring
      rw [integral_congr_ae (Eventually.of_forall hpt), hI]
      simp [hx]
    · have hset : {y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y} = (∅ : Set ℝ) := by
        ext y
        simp only [Set.mem_ofPred_eq, mem_empty_iff_false]
        constructor
        · rintro ⟨h1, -⟩
          linarith
        · exact fun h => h.elim
      have hI : ∫ y, ({y : ℝ | b < x ∧ b < r * x + √(1 - r ^ 2) * y}).indicator
            (fun _ : ℝ ↦ (1:ℝ)) y ∂(gaussianReal 0 1) = 0 := by
        rw [hset, integral_indicator MeasurableSet.empty, setIntegral_empty]
      rw [integral_congr_ae (Eventually.of_forall hpt), hI]
      simp [hx]
  rw [hint1, hint2, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only
  rw [hsec y]
  by_cases hy : b < y <;> simp [hy]


/-! ### The no-upper-tail-dependence bound and limit -/

/-- **Split bound for the upper-tail quadrant**: with `0 ≤ r`, `r² < 1`, `0 ≤ b ≤ M`, the
probability that both Cholesky coordinates exceed `b` is at most the conditional first-coordinate
exceedance at `M` times the second margin's tail, plus the second margin's tail at `M`. -/
private theorem survival_quadrant_le {r : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 < 1) {b M : ℝ}
    (hbM : b ≤ M) :
    stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
      ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) + Phi (-M) := by
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  rw [real_stdNormalPair_survival_quadrant hr2 b]
  set f : ℝ → ℝ := fun y ↦ Phi ((r * y - b) / √(1 - r ^ 2)) with hfdef
  have hfmeas : Measurable f := by fun_prop
  have hf0 : ∀ y : ℝ, 0 ≤ f y := fun y ↦ Phi_nonneg _
  have hf1 : ∀ y : ℝ, f y ≤ 1 := fun y ↦ Phi_le_one _
  have hunion : (Ioi (b:ℝ)) = Ioc b M ∪ Ioi M := by
    ext y
    constructor
    · intro h
      by_cases h2 : y ≤ M
      · exact Or.inl (by simpa [mem_Ioc] using ⟨h, h2⟩)
      · exact Or.inr (by simpa [mem_Ioi] using lt_of_not_ge h2)
    · rintro (h | h)
      · exact Set.mem_Ioi.2 h.1
      · exact Set.mem_Ioi.2 (lt_of_le_of_lt hbM (Set.mem_Ioi.1 h))
  have hintBdd : ∀ g : ℝ → ℝ, Measurable g → (∀ y, 0 ≤ g y) → (∀ y, g y ≤ 1) →
      ∀ s : Set ℝ, IntegrableOn g s (gaussianReal 0 1) := fun g hg hpos hbound s ↦
    (integrable_const (1:ℝ) (μ := (gaussianReal 0 1).restrict s)).mono hg.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hpos y), abs_one]
        exact hbound y)
  have hfint : IntegrableOn f (Ioc b M) (gaussianReal 0 1) := hintBdd f hfmeas hf0 hf1 _
  have hfint2 : IntegrableOn f (Ioi M) (gaussianReal 0 1) := hintBdd f hfmeas hf0 hf1 _
  have hint1 : ∫ y in Ioc b M, f y ∂(gaussianReal 0 1)
      ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) := by
    have hrσ : 0 ≤ r * √(1 - r ^ 2) := mul_nonneg hr hσ.le
    have hsup : ∀ y ∈ Ioc b M, f y ≤ Phi ((r * M - b) / √(1 - r ^ 2)) := fun y hy ↦
      Phi_le_Phi (by
        show (r * y - b) / √(1 - r ^ 2) ≤ (r * M - b) / √(1 - r ^ 2)
        exact (div_le_div_iff₀ hσ hσ).2 (by
          nlinarith [mul_le_mul_of_nonneg_left hy.2 hr, hrσ]))
    have hmargin : (gaussianReal 0 1).real (Ioi b) = Phi (-b) := by
      rw [measureReal_def, gaussianReal_Ioi_toReal]
    calc ∫ y in Ioc b M, f y ∂(gaussianReal 0 1)
        ≤ ∫ y in Ioc b M, Phi ((r * M - b) / √(1 - r ^ 2)) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on₀ hfint
            (hintBdd (fun _ : ℝ ↦ Phi ((r * M - b) / √(1 - r ^ 2))) (by fun_prop)
              (fun _ => Phi_nonneg ((r * M - b) / √(1 - r ^ 2)))
              (fun _ => Phi_le_one ((r * M - b) / √(1 - r ^ 2))) _)
            measurableSet_Ioc.nullMeasurableSet hsup
      _ = Phi ((r * M - b) / √(1 - r ^ 2)) * (gaussianReal 0 1).real (Ioc b M) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ Phi ((r * M - b) / √(1 - r ^ 2)) * Phi (-b) := by
          have h2 : (gaussianReal 0 1).real (Ioc b M) ≤ (gaussianReal 0 1).real (Ioi b) :=
            measureReal_mono Ioc_subset_Ioi_self
          rw [← hmargin]
          exact mul_le_mul_of_nonneg_left h2 (Phi_nonneg _)
  have hint2 : ∫ y in Ioi M, f y ∂(gaussianReal 0 1) ≤ Phi (-M) := by
    calc ∫ y in Ioi M, f y ∂(gaussianReal 0 1)
        ≤ ∫ y in Ioi M, (1:ℝ) ∂(gaussianReal 0 1) :=
          setIntegral_mono_on₀ hfint2
            ((integrable_const (1:ℝ) (μ := (gaussianReal 0 1).restrict (Ioi M))))
            measurableSet_Ioi.nullMeasurableSet (fun y _ ↦ hf1 y)
      _ = (gaussianReal 0 1).real (Ioi M) := by rw [setIntegral_const, smul_eq_mul, mul_one]
      _ = Phi (-M) := by rw [measureReal_def, gaussianReal_Ioi_toReal]
  rw [hunion, setIntegral_union (s := Ioc b M) (t := Ioi M)
    ((Set.Ioi_disjoint_Iic le_rfl).symm.mono Ioc_subset_Iic_self subset_rfl) measurableSet_Ioi
    hfint hfint2]
  linarith


/-- The inverse standard normal CDF tends to `+∞` as the argument tends to `1` from below. -/
private theorem tendsto_PhiInv_nhdsWithin_one_atTop :
    Tendsto (fun q : ℝ ↦ PhiInv q) (𝓝[Ioo (0 : ℝ) 1] 1) Filter.atTop := by
  refine tendsto_atTop.mpr fun b ↦ ?_
  have hS : {q : ℝ | q ∈ Ioo (0 : ℝ) 1 ∧ b ≤ PhiInv q} ∈ 𝓝[Ioo (0 : ℝ) 1] 1 := by
    refine mem_nhdsWithin.2 ⟨Ioo (Phi b) (1 + 1), isOpen_Ioo, ?_, ?_⟩
    · exact Set.mem_Ioo.2 ⟨(Phi_mem_Ioo b).2, by norm_num⟩
    · intro t ht
      rw [Set.mem_inter_iff] at ht
      exact Set.mem_ofPred.mpr ⟨ht.2, le_of_lt ((lt_PhiInv_iff ht.2).2 (Set.mem_Ioo.1 ht.1).1)⟩
  exact Filter.eventually_of_mem hS (fun q hq ↦ (Set.mem_ofPred.mp hq).2)

/-- **No upper tail dependence of the Gaussian factor copula**: for `0 ≤ r`, `r² < 1`, the ratio
of the joint upper-tail probability of the Cholesky pair to the single margin's tail tends to
`0` as the common threshold tends to `+∞`. -/
private theorem tendsto_survival_quadrant_div {r : ℝ} (hr : 0 ≤ r) (hr2 : r ^ 2 < 1) :
    Tendsto (fun b : ℝ ↦ stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
        / Phi (-b)) Filter.atTop (𝓝 0) := by
  obtain ⟨δ, hδ0, hδr⟩ : ∃ δ : ℝ, 0 < δ ∧ r * (1 + δ) < 1 := by
    rcases eq_or_lt_of_le hr with h0 | h0
    · exact ⟨1, one_pos, by subst h0; norm_num⟩
    · have hr1 : r < 1 := (sq_lt_one_iff₀ (le_of_lt h0)).1 hr2
      have hprod : r * (1 + (1 - r) / (2 * r)) = r + (1 - r) / 2 := by
        field_simp
      exact ⟨(1 - r) / (2 * r), div_pos (by linarith) (by linarith),
        by linarith [hprod, hr1]⟩
  have hσ : 0 < √(1 - r ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hcoef : ((r * (1 + δ) - 1) / √(1 - r ^ 2)) < 0 := by
    have h2 : (r * (1 + δ) - 1) < 0 := by linarith
    have hEq : ((r * (1 + δ) - 1) / √(1 - r ^ 2))
        = (r * (1 + δ) - 1) * (√(1 - r ^ 2))⁻¹ := by
      field_simp
    rw [hEq]
    exact mul_neg_of_neg_of_pos h2 (inv_pos.2 hσ)
  refine squeeze_zero'
    (g := fun b : ℝ ↦ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + 1 / ((1 + δ) * b))
    (Eventually.of_forall fun b ↦ div_nonneg measureReal_nonneg (Phi_nonneg _)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 / δ)] with b hb
    have hb0 : 0 ≤ b := le_trans (by positivity) hb
    have hδb : 1 ≤ δ * b := mul_comm b δ ▸ (div_le_iff₀ hδ0).1 hb
    have hMb1 : b + 1 ≤ (1 + δ) * b := by nlinarith [hδb]
    have hMpos : 0 < (1 + δ) * b := by linarith [hMb1]
    have hden : 0 < Phi (-b) := (Phi_mem_Ioo (-b)).1
    have hMills : Phi (-((1 + δ) * b)) ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / ((1 + δ) * b) := by
      have h := neg_mul_Phi_le_gaussianPDFReal (-((1 + δ) * b))
      simp only [gaussianPDFReal_zero_one_neg, neg_neg] at h
      rw [mul_comm] at h
      exact (le_div_iff₀ hMpos).2 h
    have hlow : gaussianPDFReal 0 1 (b + 1) ≤ Phi (-b) := by
      rw [Phi_neg b]
      exact gaussianPDFReal_one_add_le_one_sub_Phi hb0
    have hdens : gaussianPDFReal 0 1 ((1 + δ) * b) ≤ gaussianPDFReal 0 1 (b + 1) :=
      gaussianPDFReal_zero_one_le_of_abs_le (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by nlinarith [hb, hδb])]
        exact hMb1)
    have hstep2 : Phi (-((1 + δ) * b)) / Phi (-b) ≤ 1 / ((1 + δ) * b) := by
      calc Phi (-((1 + δ) * b)) / Phi (-b)
          ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / ((1 + δ) * b) / Phi (-b) :=
            (div_le_div_iff_of_pos_right hden).2 hMills
        _ = gaussianPDFReal 0 1 ((1 + δ) * b) / (((1 + δ) * b) * Phi (-b)) := by rw [div_div]
        _ ≤ gaussianPDFReal 0 1 ((1 + δ) * b) / (((1 + δ) * b) * gaussianPDFReal 0 1 (b + 1)) :=
            div_le_div_of_nonneg_left (gaussianPDFReal_nonneg 0 1 _)
              (mul_pos hMpos (gaussianPDFReal_pos 0 1 (b + 1) (by simp)))
              (mul_le_mul_of_nonneg_left hlow hMpos.le)
        _ ≤ 1 / ((1 + δ) * b) := by
            refine (div_le_div_iff₀ (mul_pos hMpos (gaussianPDFReal_pos 0 1 (b + 1) (by simp)))
              hMpos).2 ?_
            rw [mul_comm (gaussianPDFReal 0 1 ((1 + δ) * b)), one_mul]
            exact mul_le_mul_of_nonneg_left hdens hMpos.le
    have hchain : stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
        / Phi (-b)
        ≤ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + 1 / ((1 + δ) * b) := by
      have hstep1 : stdNormalPair.real {p : ℝ × ℝ | b < p.2 ∧ b < r * p.2 + √(1 - r ^ 2) * p.1}
          / Phi (-b)
          ≤ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) + Phi (-((1 + δ) * b)) / Phi (-b) := by
        refine (div_le_iff₀ hden).2 ?_
        rw [add_mul, div_mul_cancel₀ _ (ne_of_gt hden)]
        exact survival_quadrant_le hr hr2 (by linarith [hMb1])
      linarith
    exact hchain
  · have hterm1 : Tendsto (fun b : ℝ ↦ Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)))
        Filter.atTop (𝓝 0) := by
      have hcomp0 : Tendsto (fun b : ℝ ↦ ((r * (1 + δ) - 1) / √(1 - r ^ 2)) * b) Filter.atTop
          Filter.atBot := (tendsto_const_mul_atBot_of_neg hcoef).2 tendsto_id
      have hcomp : Tendsto (fun b : ℝ ↦ b * ((r * (1 + δ) - 1) / √(1 - r ^ 2))) Filter.atTop
          Filter.atBot :=
        Tendsto.congr' (Eventually.of_forall fun b ↦
          mul_comm ((r * (1 + δ) - 1) / √(1 - r ^ 2)) b) hcomp0
      have hEq : ∀ b : ℝ, Phi (b * ((r * (1 + δ) - 1) / √(1 - r ^ 2)))
          = Phi ((r * ((1 + δ) * b) - b) / √(1 - r ^ 2)) := by
        intro b
        have h : (r * ((1 + δ) * b) - b) / √(1 - r ^ 2)
            = b * ((r * (1 + δ) - 1) / √(1 - r ^ 2)) := by
          field_simp
        rw [h]
      exact Tendsto.congr' (Eventually.of_forall hEq) (tendsto_Phi_atBot.comp hcomp)
    have hterm2 : Tendsto (fun b : ℝ ↦ 1 / ((1 + δ) * b)) Filter.atTop (𝓝 0) := by
      have hEq : ∀ b : ℝ, (1 + δ)⁻¹ * (b : ℝ)⁻¹ = 1 / ((1 + δ) * b) := by
        intro b
        field_simp
      have hc : Tendsto (fun _ : ℝ ↦ (1 + δ)⁻¹) Filter.atTop (𝓝 ((1 + δ)⁻¹)) :=
        tendsto_const_nhds
      have hlim : Tendsto (fun x : ℝ ↦ (1 + δ)⁻¹ * x⁻¹) Filter.atTop (𝓝 0) := by
        simpa using hc.mul tendsto_inv_atTop_zero
      exact Tendsto.congr' (Eventually.of_forall hEq) hlim
    simpa using hterm1.add hterm2

/-! ### No upper tail dependence -/

/-- **The latent pair has no upper tail dependence**: for `ρ² < 1` and `i ≠ j`, the joint upper
tail of two latent coordinates relative to the single tail tends to `0`,
`P(Xᵢ > b, Xⱼ > b) / P(Xᵢ > b) → 0` as `b → +∞` (the denominator is `Φ(−b)`). At `ρ² = 1` the
pair is comonotone and the ratio is identically `1`, so the hypothesis is load-bearing. -/
public theorem tendsto_gaussianFactorVec_upperTail (hρ2 : ρ ^ 2 < 1) {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun b : ℝ ↦ (stdNormalFactors n).real
          {z | b < gaussianFactorVec ρ z i ∧ b < gaussianFactorVec ρ z j} / Phi (-b))
      Filter.atTop (𝓝 0) := by
  refine Tendsto.congr' (Eventually.of_forall fun b ↦ ?_)
    (tendsto_survival_quadrant_div (by positivity) ((sq_lt_one_iff₀ (sq_nonneg ρ)).2 hρ2))
  have hρnn : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hρIcc : ρ ∈ Icc (-1) 1 := ⟨by nlinarith, by nlinarith⟩
  have hmeas : Measurable fun z : ℝ × (Fin n → ℝ) ↦
      (gaussianFactorVec ρ z i, gaussianFactorVec ρ z j) := by fun_prop
  simp only []
  have hSbox : MeasurableSet {p : ℝ × ℝ | b < p.1 ∧ b < p.2} := by
    have hEq : {p : ℝ × ℝ | b < p.1 ∧ b < p.2} = Ioi b ×ˢ Ioi b := rfl
    rw [hEq]
    exact (measurableSet_Ioi (a := b)).prod measurableSet_Ioi
  rw [show {z : ℝ × (Fin n → ℝ) | b < gaussianFactorVec ρ z i ∧ b < gaussianFactorVec ρ z j}
      = (fun z ↦ (gaussianFactorVec ρ z i, gaussianFactorVec ρ z j)) ⁻¹'
        {p : ℝ × ℝ | b < p.1 ∧ b < p.2} from rfl,
    ← map_measureReal_apply hmeas hSbox,
    map_pair_gaussianFactorVec (ρ := ρ) hρIcc hij,
    bivariateNormalLaw,
    map_measureReal_apply (measurable_choleskyPair (ρ ^ 2)) hSbox]
  rw [show (choleskyPair (ρ ^ 2)) ⁻¹' {p : ℝ × ℝ | b < p.1 ∧ b < p.2}
      = {p : ℝ × ℝ | b < p.2 ∧ b < ρ ^ 2 * p.2 + √(1 - (ρ ^ 2) ^ 2) * p.1} from by
        ext p
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, choleskyPair_apply, and_comm]]

/-- **The one-factor Gaussian copula has no upper tail dependence** (`BagariaFIDP`, ch. 18,
Thm 18.4): for `ρ² < 1` and `i ≠ j` the upper tail dependence coefficient vanishes,
`P(Uᵢ > q, Uⱼ > q) / (1 − q) → 0` as `q → 1⁻`. At `ρ² = 1` the copula is comonotone and the
coefficient is `1`. -/
public theorem tendsto_gaussianFactorCopula_upperTail (hρ : ρ ∈ Icc (-1) 1) (hρ2 : ρ ^ 2 < 1)
    {i j : Fin n} (hij : i ≠ j) :
    Tendsto (fun q : ℝ ↦ (gaussianFactorCopula n ρ).real {u | q < u i ∧ q < u j} / (1 - q))
      (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 0) := by
  have hΦ := tendsto_gaussianFactorVec_upperTail hρ2 hij
  have hgt : ∀ q ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, PhiInv q < x ↔ q < Phi x := fun q hq x => by
    constructor
    · intro h
      have h2 := strictMono_Phi h
      rwa [Phi_PhiInv hq] at h2
    · intro h
      have h2 : Phi (PhiInv q) < Phi x := by rwa [Phi_PhiInv hq]
      exact strictMono_Phi.lt_iff_lt (a := PhiInv q) (b := x) |>.mp h2
  refine Tendsto.congr' ?_ (Tendsto.comp hΦ tendsto_PhiInv_nhdsWithin_one_atTop)
  filter_upwards [self_mem_nhdsWithin] with q hq
  have hmeas : Measurable fun z : ℝ × (Fin n → ℝ) ↦ fun i ↦ Phi (gaussianFactorVec ρ z i) := by
    fun_prop
  have hS : MeasurableSet {u : Fin n → ℝ | q < u i ∧ q < u j} := by
    have hmeasE : Measurable fun u : Fin n → ℝ ↦ (u i, u j) := by fun_prop
    have hpre : {u : Fin n → ℝ | q < u i ∧ q < u j}
        = (fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' {p : ℝ × ℝ | q < p.1 ∧ q < p.2} := rfl
    rw [hpre]
    exact hmeasE ((measurableSet_Ioi (a := q)).prod measurableSet_Ioi)
  have hPhi : Phi (-(PhiInv q)) = 1 - q := by rw [Phi_neg, Phi_PhiInv hq]
  have hnum : (gaussianFactorCopula n ρ).real {u : Fin n → ℝ | q < u i ∧ q < u j}
      = (stdNormalFactors n).real
          {z | PhiInv q < gaussianFactorVec ρ z i ∧ PhiInv q < gaussianFactorVec ρ z j} := by
    rw [gaussianFactorCopula_eq_map hρ, map_measureReal_apply hmeas hS]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    exact ⟨fun h => ⟨(hgt q hq _).2 h.1, (hgt q hq _).2 h.2⟩,
      fun h => ⟨(hgt q hq _).1 h.1, (hgt q hq _).1 h.2⟩⟩
  simp only [Function.comp_apply, hnum, hPhi]

/-! ### The distribution function as an integral over the systematic factor -/

/-- **Distribution function by fibers**: for `ρ ∈ (−1, 1)` and `u ∈ (0,1)ⁿ`,
`C_ρ(u) = ∫ ∏ᵢ Φ((Φ⁻¹(uᵢ) − ρ x)/√(1−ρ²)) dγ(x)`: conditioning on the systematic factor makes
the names independent, each conditional margin being the normal CDF at the shifted, rescaled
threshold. -/
private lemma real_gaussianFactorCopula_Iic (hρ : ρ ∈ Ioo (-1) 1) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    (gaussianFactorCopula n ρ).real (Iic u)
      = ∫ x : ℝ, ∏ i, Phi ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2)) ∂(gaussianReal 0 1) := by
  have hρσ : 0 < √(1 - ρ ^ 2) := Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])
  have hρIcc : ρ ∈ Icc (-1) 1 := ⟨le_of_lt hρ.1, le_of_lt hρ.2⟩
  rw [gaussianFactorCopula_real_Iic hρIcc u hu]
  have hSd : {z : ℝ × (Fin n → ℝ) | gaussianFactorVec ρ z ≤ fun i ↦ PhiInv (u i)}
      = {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)} := rfl
  rw [hSd]
  have hmeasF : Measurable fun z : ℝ × (Fin n → ℝ) ↦ fun i ↦ ρ * z.1 + √(1 - ρ ^ 2) * z.2 i :=
    measurable_pi_iff.2 fun i ↦ by fun_prop
  have hIicEq : (Iic (fun i ↦ PhiInv (u i)) : Set (Fin n → ℝ))
      = Set.pi univ (fun i ↦ Iic (PhiInv (u i))) := by
    ext w
    simp [Pi.le_def]
  have hpre : {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}
      = (fun z : ℝ × (Fin n → ℝ) ↦ fun i ↦ ρ * z.1 + √(1 - ρ ^ 2) * z.2 i) ⁻¹'
          Iic (fun i ↦ PhiInv (u i)) := rfl
  have hmeasS : MeasurableSet
      {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)} := by
    rw [hpre, hIicEq]
    exact hmeasF ((measurableSet_pi (t := fun i ↦ Iic (PhiInv (u i))) Set.countable_univ).2
      (Or.inl fun i _ ↦ measurableSet_Iic))
  have hint1 : (stdNormalFactors n).real
        {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}
      = ∫ z, {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
          (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ)) z ∂(stdNormalFactors n) := by
    rw [integral_indicator hmeasS]
    simp
  have hint2 : ∫ z,
        {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
          (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ)) z ∂(stdNormalFactors n)
      = ∫ x, ∫ w,
          {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
            (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ)) (x, w) ∂(stdNormalVec (Fin n))
            ∂(gaussianReal 0 1) := by
    rw [stdNormalFactors]
    exact integral_prod
      ({z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
        (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ))) ((integrable_const (1:ℝ)).indicator hmeasS)
  have hsec : ∀ x : ℝ,
      ∫ w, {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
          (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ)) (x, w) ∂(stdNormalVec (Fin n))
      = ∏ i, Phi ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2)) := by
    intro x
    have hpt : ∀ w : Fin n → ℝ,
        {z : ℝ × (Fin n → ℝ) | ∀ i, ρ * z.1 + √(1 - ρ ^ 2) * z.2 i ≤ PhiInv (u i)}.indicator
            (fun _ : ℝ × (Fin n → ℝ) ↦ (1:ℝ)) (x, w)
        = ({w : Fin n → ℝ | ∀ i, ρ * x + √(1 - ρ ^ 2) * w i ≤ PhiInv (u i)}).indicator
            (fun _ : Fin n → ℝ ↦ (1:ℝ)) w := by
      intro w
      by_cases hw : ∀ i, ρ * x + √(1 - ρ ^ 2) * w i ≤ PhiInv (u i)
      · rw [Set.indicator_of_mem (by simpa using hw), Set.indicator_of_mem (by simpa using hw)]
      · rw [Set.indicator_of_notMem (by simpa using hw),
          Set.indicator_of_notMem (by simpa using hw)]
    rw [integral_congr_ae (Eventually.of_forall hpt)]
    have hSx : {w : Fin n → ℝ | ∀ i, ρ * x + √(1 - ρ ^ 2) * w i ≤ PhiInv (u i)}
        = Set.pi univ (fun i ↦ Iic ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2))) := by
      ext w
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_Iic, Set.mem_univ, true_implies]
      exact forall_congr' fun i ↦
        ⟨fun h => (le_div_iff₀ hρσ).2 (by rw [mul_comm]; linarith),
          fun h => by
            have h2 := (le_div_iff₀ hρσ).1 h
            rw [mul_comm] at h2
            linarith⟩
    rw [hSx]
    have hI : ∫ w, (Set.pi univ fun i ↦ Iic ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2))).indicator
          (fun _ : Fin n → ℝ ↦ (1:ℝ)) w ∂(stdNormalVec (Fin n))
        = (stdNormalVec (Fin n)).real
            (Set.pi univ fun i ↦ Iic ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2))) := by
      rw [integral_indicator ((measurableSet_pi (t := fun i ↦
        Iic ((PhiInv (u i) - ρ * x) / √(1 - ρ ^ 2))) Set.countable_univ).2
        (Or.inl fun i _ ↦ measurableSet_Iic))]
      simp
    rw [hI, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun i _ ↦ by
      rw [← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
      exact congrFun cdf_gaussianReal_zero_one _
  rw [hint1, hint2]
  exact integral_congr_ae (Eventually.of_forall hsec)

/-- `Φ(minᵢ Φ⁻¹(uᵢ)) = minᵢ uᵢ` on `(0,1)ⁿ`: the normal CDF commutes with finite minima of
quantiles. -/
private lemma Phi_inf_inv_min [Nonempty (Fin n)] (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    Phi (Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) (fun i : Fin n ↦ PhiInv (u i)))
      = Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) u := by
  obtain ⟨i₁, -, ht₁⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n))
    (fun i : Fin n ↦ PhiInv (u i))
  obtain ⟨i₀, -, hui⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n)) u
  have hle₁ : PhiInv (u i₁) ≤ PhiInv (u i₀) := by
    rw [← ht₁]
    exact Finset.inf'_le (fun i : Fin n ↦ PhiInv (u i)) (Finset.mem_univ i₀)
  have h2 : u i₀ ≤ u i₁ := by
    rw [← hui]
    exact Finset.inf'_le u (Finset.mem_univ i₁)
  have hle₂ : PhiInv (u i₀) ≤ PhiInv (u i₁) := by
    by_cases h : PhiInv (u i₁) < PhiInv (u i₀)
    · exact absurd ((strictMonoOn_PhiInv.lt_iff_lt (hu i₁) (hu i₀)).mp h) (by linarith)
    · exact le_of_not_gt h
  rw [ht₁, le_antisymm hle₁ hle₂, hui]
  exact Phi_PhiInv (hu i₀)

/-- `√(1−ρ²)⁻¹ → +∞` along `ρ → c` for either endpoint `c = ±1` of the loading interval. -/
theorem tendsto_inv_sqrt_sub_sq_atTop {c : ℝ} (hc2 : c ^ 2 = 1) :
    Tendsto (fun ρ : ℝ ↦ (√(1 - ρ ^ 2))⁻¹) (𝓝[Ioo (-1) 1] c) Filter.atTop := by
  have hσ0 : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2)) (𝓝[Ioo (-1) 1] c) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (((Real.continuous_sqrt).comp (continuous_const.sub (continuous_pow 2))).tendsto'
          c 0 (by change Real.sqrt (1 - c ^ 2) = 0; rw [hc2, sub_self]; exact
            Real.sqrt_zero)).mono_left (nhdsWithin_le_nhds)
    · exact Filter.eventually_of_mem self_mem_nhdsWithin
        (fun ρ hρ ↦ Set.mem_Ioi.2 (Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])))
  exact hσ0.inv_tendsto_nhdsGT_zero

/-- The per-name conditional margin `Φ((t − ρ x)/√(1−ρ²))` tends to `1` along `ρ → c = ±1`
when the limiting numerator `t − c x` is positive. -/
private lemma tendsto_Phi_div_atTop_atEnd {c x : ℝ} (hc2 : c ^ 2 = 1) (t : ℝ)
    (hpos : 0 < t - c * x) :
    Tendsto (fun ρ : ℝ ↦ Phi ((t - ρ * x) / √(1 - ρ ^ 2))) (𝓝[Ioo (-1) 1] c) (𝓝 1) := by
  have hnum : Tendsto (fun ρ : ℝ ↦ t - ρ * x) (𝓝[Ioo (-1) 1] c) (𝓝 (t - c * x)) :=
    (((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt).tendsto).mono_left
      (nhdsWithin_le_nhds)
  have hq : Tendsto (fun ρ : ℝ ↦ (t - ρ * x) * (√(1 - ρ ^ 2))⁻¹)
      (𝓝[Ioo (-1) 1] c) Filter.atTop := hnum.pos_mul_atTop hpos (tendsto_inv_sqrt_sub_sq_atTop hc2)
  exact (tendsto_Phi_atTop.comp hq).congr'
    (Eventually.of_forall fun ρ ↦ by simp only [Function.comp_apply, div_eq_mul_inv])

/-- The per-name conditional margin `Φ((t − ρ x)/√(1−ρ²))` tends to `0` along `ρ → c = ±1`
when the limiting numerator `t − c x` is negative. -/
private lemma tendsto_Phi_div_atBot_atEnd {c x : ℝ} (hc2 : c ^ 2 = 1) (t : ℝ)
    (hneg : t - c * x < 0) :
    Tendsto (fun ρ : ℝ ↦ Phi ((t - ρ * x) / √(1 - ρ ^ 2))) (𝓝[Ioo (-1) 1] c) (𝓝 0) := by
  have hnum : Tendsto (fun ρ : ℝ ↦ t - ρ * x) (𝓝[Ioo (-1) 1] c) (𝓝 (t - c * x)) :=
    (((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt).tendsto).mono_left
      (nhdsWithin_le_nhds)
  have hq : Tendsto (fun ρ : ℝ ↦ (t - ρ * x) * (√(1 - ρ ^ 2))⁻¹)
      (𝓝[Ioo (-1) 1] c) Filter.atBot := hnum.neg_mul_atTop hneg (tendsto_inv_sqrt_sub_sq_atTop hc2)
  exact (tendsto_Phi_atBot.comp hq).congr'
    (Eventually.of_forall fun ρ ↦ by simp only [Function.comp_apply, div_eq_mul_inv])

/-! ### The independence limit -/

/-- **The independence limit** (`BagariaFIDP`, ch. 18): the one-factor Gaussian copula's
distribution function tends to the independence copula's, `C_ρ(u) → ∏ᵢ uᵢ`, as the loading
`ρ → 0`. -/
public theorem tendsto_gaussianFactorCopula_real_Iic_zero (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦ (gaussianFactorCopula n r).real (Iic u)) (𝓝[Ioo (-1) 1] 0)
      (𝓝 ((independenceCopula (Fin n)).real (Iic u))) := by
  have huIcc : ∀ i, u i ∈ Icc 0 1 := fun i ↦ ⟨le_of_lt (hu i).1, le_of_lt (hu i).2⟩
  rw [independenceCopula_real_Iic u huIcc]
  have hval : ∀ r ∈ Ioo (-1) 1, (gaussianFactorCopula n r).real (Iic u)
      = ∫ x : ℝ, ∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)) ∂(gaussianReal 0 1) :=
    fun r hρ ↦ real_gaussianFactorCopula_Iic hρ hu
  have hcont : ∀ r ∈ Ioo (-1) 1, ∀ i, Continuous
      fun x : ℝ ↦ (PhiInv (u i) - r * x) / √(1 - r ^ 2) := by
    intro r hρ i
    exact Continuous.div (continuous_const.sub (continuous_const.mul continuous_id))
      continuous_const
      (fun x ↦ ne_of_gt (Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2])))
  have hmeasF : ∀ r ∈ Ioo (-1) 1, AEStronglyMeasurable
      (fun x : ℝ ↦ ∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) (gaussianReal 0 1) :=
    fun r hρ ↦ (Continuous.measurable (continuous_finsetProd Finset.univ
      fun i _ ↦ (continuous_Phi.comp (hcont r hρ i)))).aestronglyMeasurable
  have hlim : ∀ᵐ x : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun r : ℝ ↦ ∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)))
        (𝓝[Ioo (-1) 1] 0) (𝓝 (∏ i, u i)) := by
    refine Eventually.of_forall fun x ↦ ?_
    have hfac1 : ∀ i : Fin n, Tendsto
        (fun r : ℝ ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) (𝓝[Ioo (-1) 1] 0) (𝓝 (u i)) := by
      intro i
      have hcd0 : ContinuousAt (fun r : ℝ ↦ (PhiInv (u i) - r * x) / √(1 - r ^ 2)) 0 :=
        ContinuousAt.div
          ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt)
          (((Real.continuous_sqrt).comp (continuous_const.sub (continuous_pow 2))).continuousAt)
          (by norm_num)
      have h3 : Tendsto (fun r : ℝ ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)))
          (𝓝 (0:ℝ)) (𝓝 (((fun r : ℝ ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) 0))) :=
        ((continuous_Phi.continuousAt).comp hcd0).tendsto
      have hv : ((fun r : ℝ ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) 0) = u i := by
        simp [Phi_PhiInv (hu i)]
      rw [hv] at h3
      exact h3.mono_left (nhdsWithin_le_nhds)
    exact tendsto_finsetProd Finset.univ (fun i _ ↦ hfac1 i)
  refine Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦
    (hval r hρ).symm) ?_
  simpa using tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1:ℝ))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦ hmeasF r hρ)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r _ ↦
      Eventually.of_forall fun x ↦ by
        change ‖(∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)) : ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Phi_nonneg _)]
        exact Finset.prod_le_one₀ (fun i _ ↦ Phi_nonneg _) fun i _ ↦ Phi_le_one _)
    (integrable_const (1:ℝ)) hlim

/-! ### The comonotone limits -/

/-- **The comonotone limit from above** (`BagariaFIDP`, ch. 18): `C_ρ(u) → M(u) = minᵢ uᵢ`
pointwise on the distribution function as the loading `ρ → 1`. At `ρ = 1` the copula is
comonotone, so the limit is the upper Fréchet–Hoeffding bound. -/
public theorem tendsto_gaussianFactorCopula_real_Iic_one [Nonempty (Fin n)]
    (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦ (gaussianFactorCopula n r).real (Iic u)) (𝓝[Ioo (-1) 1] 1)
      (𝓝 ((comonotoneCopula (Fin n)).real (Iic u))) := by
  have huIcc : ∀ i, u i ∈ Icc 0 1 := fun i ↦ ⟨le_of_lt (hu i).1, le_of_lt (hu i).2⟩
  rw [comonotoneCopula_real_Iic u huIcc]
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n))
    (fun i : Fin n ↦ PhiInv (u i))
  set m : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := Fin n))
    (fun i : Fin n ↦ PhiInv (u i)) with hm
  have hval : ∫ x : ℝ, (Iio m).indicator (fun _ : ℝ ↦ (1:ℝ)) x ∂(gaussianReal 0 1)
      = Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) u := by
    have hIio : (gaussianReal (0:ℝ) 1).real (Iio m)
        = Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) u := by
      have hphi : (gaussianReal (0:ℝ) 1).real (Iio m) = Phi m := by
        have hNull : NullSingletonClass (gaussianReal (0:ℝ) 1) :=
          nullSingletonClass_gaussianReal one_ne_zero
        have h0 : (gaussianReal (0:ℝ) 1) {m} = 0 :=
          @NullSingletonClass.measure_singleton (α := ℝ) (m0 := _) (μ := gaussianReal (0:ℝ) 1)
            (nullSingletonClass_gaussianReal one_ne_zero) m
        have hdec : (gaussianReal (0:ℝ) 1) (Iic m)
            = (gaussianReal (0:ℝ) 1) (Iio m) + (gaussianReal (0:ℝ) 1) {m} := by
          rw [show (Iic m : Set ℝ) = Iio m ∪ {m} by
            ext z
            simp only [Set.mem_Iic, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff,
              le_iff_lt_or_eq],
            measure_union (Set.disjoint_singleton_right.mpr (lt_irrefl m))
              (measurableSet_singleton m)]
        have h4 : (gaussianReal (0:ℝ) 1) (Iic m) = (gaussianReal (0:ℝ) 1) (Iio m) := by
          rw [hdec, h0, add_zero]
        rw [measureReal_def, ← h4, ← measureReal_def, ← ProbabilityTheory.cdf_eq_real]
        exact congrFun cdf_gaussianReal_zero_one _
      rw [hphi, hm, Phi_inf_inv_min hu]
    rw [integral_indicator measurableSet_Iio,
      show (∫ x in Iio m, (1:ℝ) ∂(gaussianReal 0 1))
          = (gaussianReal (0:ℝ) 1).real (Iio m) from by simp]
    rw [hIio]
  have hae : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ m := by
    rw [MeasureTheory.ae_iff]
    have hNull : NullSingletonClass (gaussianReal (0:ℝ) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    have hms := @NullSingletonClass.measure_singleton (α := ℝ) (m0 := _) (μ := gaussianReal (0:ℝ) 1)
      (nullSingletonClass_gaussianReal one_ne_zero) m
    simp [hms]
  have hlim : ∀ᵐ x : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun r : ℝ ↦ ∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)))
        (𝓝[Ioo (-1) 1] 1)
        (𝓝 ((Iio m).indicator (fun _ : ℝ ↦ (1:ℝ)) x)) := by
    filter_upwards [hae] with x hx
    by_cases hxm : x < m
    · rw [Set.indicator_of_mem (Set.mem_Iio.2 hxm)]
      simpa using tendsto_finsetProd Finset.univ fun i _ ↦
        tendsto_Phi_div_atTop_atEnd (c := 1) (by norm_num) (PhiInv (u i))
          (by
            simp only [one_mul]
            linarith [Finset.inf'_le (fun i : Fin n ↦ PhiInv (u i)) (Finset.mem_univ i), hxm])
    · have hxgt : m < x := lt_of_le_of_ne (le_of_not_gt hxm) (Ne.symm hx)
      rw [Set.indicator_of_notMem (fun hh : x ∈ Iio m ↦ hxm (Set.mem_Iio.1 hh))]
      refine squeeze_zero'
        (g := fun r : ℝ ↦ Phi ((PhiInv (u i₀) - r * x) / √(1 - r ^ 2)))
        (Eventually.of_forall fun r ↦ Finset.prod_nonneg fun i _ ↦ Phi_nonneg _) ?_ ?_
      · filter_upwards with r
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun i ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) (Finset.mem_univ i₀)
        rw [← hsplit]
        exact le_trans (mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun i _ ↦ Phi_nonneg _) fun i _ ↦ Phi_le_one _) (Phi_nonneg _))
          (by rw [mul_one])
      · exact tendsto_Phi_div_atBot_atEnd (c := 1) (by norm_num) (PhiInv (u i₀))
          (by simp only [one_mul]; linarith [hmin, hxgt])
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1:ℝ))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦
      ((Continuous.measurable
          (continuous_finsetProd Finset.univ fun i _ ↦
            continuous_Phi.comp
              (Continuous.div (continuous_const.sub (continuous_const.mul continuous_id))
                continuous_const
                (fun x ↦ ne_of_gt
                  (Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2]))))))).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r _ ↦
      Eventually.of_forall fun x ↦ by
        change ‖(∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)) : ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Phi_nonneg _)]
        exact Finset.prod_le_one₀ (fun i _ ↦ Phi_nonneg _) fun i _ ↦ Phi_le_one _)
    (integrable_const (1:ℝ)) hlim
  rw [hval] at hdct
  refine Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦
    (real_gaussianFactorCopula_Iic hρ hu).symm) hdct

/-- **The comonotone limit from below**: `C_ρ(u) → M(u) = minᵢ uᵢ` pointwise on the
distribution function as the loading `ρ → −1`; the copula sees only `ρ²`. -/
public theorem tendsto_gaussianFactorCopula_real_Iic_neg_one [Nonempty (Fin n)]
    (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun r : ℝ ↦ (gaussianFactorCopula n r).real (Iic u)) (𝓝[Ioo (-1) 1] (-1))
      (𝓝 ((comonotoneCopula (Fin n)).real (Iic u))) := by
  have huIcc : ∀ i, u i ∈ Icc 0 1 := fun i ↦ ⟨le_of_lt (hu i).1, le_of_lt (hu i).2⟩
  rw [comonotoneCopula_real_Iic u huIcc]
  obtain ⟨i₀, -, hmin⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := Fin n))
    (fun i : Fin n ↦ PhiInv (u i))
  set m : ℝ := Finset.univ.inf' (Finset.univ_nonempty (α := Fin n))
    (fun i : Fin n ↦ PhiInv (u i)) with hm
  have hval : ∫ x : ℝ, (Ioi (-m)).indicator (fun _ : ℝ ↦ (1:ℝ)) x ∂(gaussianReal 0 1)
      = Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) u := by
    have hIoi : (gaussianReal (0:ℝ) 1).real (Ioi (-m))
        = Finset.univ.inf' (Finset.univ_nonempty (α := Fin n)) u := by
      rw [measureReal_def, gaussianReal_Ioi_toReal, neg_neg, hm, Phi_inf_inv_min hu]
    rw [integral_indicator measurableSet_Ioi,
      show (∫ x in Ioi (-m), (1:ℝ) ∂(gaussianReal 0 1))
          = (gaussianReal (0:ℝ) 1).real (Ioi (-m)) from by simp]
    rw [hIoi]
  have hae : ∀ᵐ x : ℝ ∂(gaussianReal 0 1), x ≠ -m := by
    rw [MeasureTheory.ae_iff]
    have hNull : NullSingletonClass (gaussianReal (0:ℝ) 1) :=
      nullSingletonClass_gaussianReal one_ne_zero
    have hms := @NullSingletonClass.measure_singleton (α := ℝ) (m0 := _) (μ := gaussianReal (0:ℝ) 1)
      (nullSingletonClass_gaussianReal one_ne_zero) (-m)
    simp [hms]
  have hlim : ∀ᵐ x : ℝ ∂(gaussianReal 0 1),
      Tendsto (fun r : ℝ ↦ ∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)))
        (𝓝[Ioo (-1) 1] (-1))
        (𝓝 ((Ioi (-m)).indicator (fun _ : ℝ ↦ (1:ℝ)) x)) := by
    filter_upwards [hae] with x hx
    by_cases hxp : -m < x
    · rw [Set.indicator_of_mem (Set.mem_Ioi.2 hxp)]
      simpa using tendsto_finsetProd Finset.univ fun i _ ↦
        tendsto_Phi_div_atTop_atEnd (c := -(1:ℝ)) (by norm_num) (PhiInv (u i))
          (by linarith [Finset.inf'_le (fun i : Fin n ↦ PhiInv (u i)) (Finset.mem_univ i), hxp])
    · have hxlt : x < -m := lt_of_le_of_ne (le_of_not_gt hxp) hx
      rw [Set.indicator_of_notMem (fun hh : x ∈ Ioi (-m) ↦ hxp (Set.mem_Ioi.1 hh))]
      refine squeeze_zero'
        (g := fun r : ℝ ↦ Phi ((PhiInv (u i₀) - r * x) / √(1 - r ^ 2)))
        (Eventually.of_forall fun r ↦ Finset.prod_nonneg fun i _ ↦ Phi_nonneg _) ?_ ?_
      · filter_upwards with r
        have hsplit := Finset.mul_prod_erase Finset.univ
          (fun i ↦ Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2))) (Finset.mem_univ i₀)
        rw [← hsplit]
        exact le_trans (mul_le_mul_of_nonneg_left
          (Finset.prod_le_one₀ (fun i _ ↦ Phi_nonneg _) fun i _ ↦ Phi_le_one _) (Phi_nonneg _))
          (by rw [mul_one])
      · exact tendsto_Phi_div_atBot_atEnd (c := -(1:ℝ)) (by norm_num) (PhiInv (u i₀))
          (by linarith [hmin, hxlt])
  have hdct := tendsto_integral_filter_of_dominated_convergence (fun _ : ℝ ↦ (1:ℝ))
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦
      ((Continuous.measurable
          (continuous_finsetProd Finset.univ fun i _ ↦
            continuous_Phi.comp
              (Continuous.div (continuous_const.sub (continuous_const.mul continuous_id))
                continuous_const
                (fun x ↦ ne_of_gt
                  (Real.sqrt_pos.2 (by nlinarith [hρ.1, hρ.2]))))))).aestronglyMeasurable)
    (Filter.eventually_of_mem self_mem_nhdsWithin fun r _ ↦
      Eventually.of_forall fun x ↦ by
        change ‖(∏ i, Phi ((PhiInv (u i) - r * x) / √(1 - r ^ 2)) : ℝ)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ Phi_nonneg _)]
        exact Finset.prod_le_one₀ (fun i _ ↦ Phi_nonneg _) fun i _ ↦ Phi_le_one _)
    (integrable_const (1:ℝ)) hlim
  rw [hval] at hdct
  refine Tendsto.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun r hρ ↦
    (real_gaussianFactorCopula_Iic hρ hu).symm) hdct

/-! ### The equicorrelated law is the latent law -/

/-- The covariance of two dual linear forms is the double sum of the coordinate covariances:
`cov[L, L'] = ∑ᵢ ∑ⱼ cᵢ cⱼ Cov(Xᵢ, Xⱼ)` with `cᵢ = L(1ᵢ)`. -/
theorem cov_dual_eq_coordSum {μ : Measure (Fin n → ℝ)} [IsProbabilityMeasure μ] [IsGaussian μ]
    (L L' : StrongDual ℝ (Fin n → ℝ)) :
    cov[L, L'; μ] = ∑ i, ∑ j, (L fun k : Fin n => if i = k then 1 else 0) *
      (L' fun k : Fin n => if j = k then 1 else 0) *
      cov[(fun a : Fin n → ℝ ↦ a i), (fun a : Fin n → ℝ ↦ a j); μ] := by
  have hmem : MemLp id 2 μ := IsGaussian.memLp_two_id
  have hcoord : ∀ i : Fin n, MemLp (fun a : Fin n → ℝ ↦ a i) 2 μ := by
    intro i
    have h1 : MemLp id 2
        (Measure.map (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) μ) := by
      rw [IsGaussian.map_eq_gaussianReal]
      exact memLp_id_gaussianReal _
    exact h1.comp_of_map
      ((by fun_prop : Measurable (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin n ↦ ℝ) i))).aemeasurable
  have hfunL : (L : (Fin n → ℝ) → ℝ)
      = fun a ↦ ∑ i, (L fun j : Fin n => if i = j then 1 else 0) * a i := by
    funext a
    rw [show L a = ∑ i, a i • (L fun j : Fin n => if i = j then 1 else 0) from
      LinearMap.pi_apply_eq_sum_univ (ι := Fin n) (R := ℝ) (M₂ := ℝ) L.toLinearMap a]
    simp [smul_eq_mul, mul_comm]
  have hfunL' : (L' : (Fin n → ℝ) → ℝ)
      = fun a ↦ ∑ i, (L' fun j : Fin n => if i = j then 1 else 0) * a i := by
    funext a
    rw [show L' a = ∑ i, a i • (L' fun j : Fin n => if i = j then 1 else 0) from
      LinearMap.pi_apply_eq_sum_univ (ι := Fin n) (R := ℝ) (M₂ := ℝ) L'.toLinearMap a]
    simp [smul_eq_mul, mul_comm]
  have hmemL : ∀ i : Fin n,
      MemLp (fun a : Fin n → ℝ ↦ (L fun k : Fin n => if i = k then 1 else 0) * a i) 2 μ :=
    fun i ↦ (hcoord i).const_mul _
  have hmemL' : ∀ i : Fin n,
      MemLp (fun a : Fin n → ℝ ↦ (L' fun k : Fin n => if i = k then 1 else 0) * a i) 2 μ :=
    fun i ↦ (hcoord i).const_mul _
  conv_lhs => rw [hfunL, hfunL']
  rw [covariance_fun_sum_fun_sum' (fun i _ ↦ hmemL i) (fun i _ ↦ hmemL' i)]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [covariance_const_mul_left, covariance_const_mul_right, mul_assoc]

set_option linter.style.haveILetI false in
/-- **The equicorrelated law is the latent law**: a centred Gaussian law on `Fin n → ℝ` with unit
variances and pairwise covariances `r` is the law of the latent vector at loading `√r`. -/
public theorem map_gaussianFactorVec_eq_of_equicorrelated (P : Measure (Fin n → ℝ))
    [IsProbabilityMeasure P] [IsGaussian P] {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1)
    (hmean : ∫ (x : Fin n → ℝ), (fun w : Fin n → ℝ ↦ w) x ∂P = 0)
    (hvar : ∀ i, Var[(fun a : Fin n → ℝ ↦ a i); P] = 1)
    (hcov : ∀ i j, i ≠ j → cov[(fun a : Fin n → ℝ ↦ a i), (fun a : Fin n → ℝ ↦ a j); P] = r) :
    P = (stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i := by
  have hρnn : 0 ≤ √r := Real.sqrt_nonneg r
  have hr' : (√r) ^ 2 ≤ 1 := by rw [Real.sq_sqrt hr]; exact hr1
  have hρIcc : √r ∈ Icc (-1) 1 :=
    ⟨by linarith, (Real.sqrt_le_left (y := 1) (by norm_num)).2 (by simpa using hr1)⟩
  set g : (ℝ × (Fin n → ℝ)) →L[ℝ] (Fin n → ℝ) :=
    ContinuousLinearMap.pi fun i ↦
      ((√r) • ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ) +
        Real.sqrt (1 - (√r) ^ 2) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))) with hgdef
  have hgf : ⇑g = fun z i ↦ gaussianFactorVec (√r) z i := by
    funext z i
    simp [hgdef, gaussianFactorVec]
  have hgm : Measurable g := by fun_prop
  have hgm2 : Measurable (fun (z : ℝ × (Fin n → ℝ)) (i : Fin n) ↦
      gaussianFactorVec (√r) z i) := by fun_prop
  haveI : IsGaussian ((stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i) := by
    rw [← hgf]
    exact isGaussian_map_of_measurable hgm
  have hcoordmeas : ∀ i : Fin n, AEStronglyMeasurable
      (fun a : Fin n → ℝ ↦ a i) ((stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i) :=
    fun i ↦ (by fun_prop : Measurable fun a : Fin n → ℝ ↦ a i) |>.aestronglyMeasurable
  have hcoordP : ∀ i : Fin n, AEStronglyMeasurable (fun a : Fin n → ℝ ↦ a i) P :=
    fun i ↦ (by fun_prop : Measurable fun a : Fin n → ℝ ↦ a i) |>.aestronglyMeasurable
  have hcovν : ∀ i j : Fin n,
      cov[(fun a : Fin n → ℝ ↦ a i), (fun a : Fin n → ℝ ↦ a j);
          (stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i]
        = cov[(fun a : Fin n → ℝ ↦ a i), (fun a : Fin n → ℝ ↦ a j); P] := by
    intro i j
    by_cases hij : i = j
    · subst hij
      rw [covariance_self (hcoordmeas i).aemeasurable,
        variance_map (hcoordmeas i).aemeasurable hgm2.aemeasurable,
        show ((fun a : Fin n → ℝ ↦ a i) ∘ fun z i ↦ gaussianFactorVec (√r) z i)
            = fun z ↦ gaussianFactorVec (√r) z i from rfl,
        variance_gaussianFactorVec hρIcc i,
        covariance_self (μ := P) (hcoordP i).aemeasurable, hvar i]
    · rw [covariance_map_fun (hcoordmeas i) (hcoordmeas j) hgm2.aemeasurable,
        covariance_gaussianFactorVec (√r) hij, Real.sq_sqrt hr, hcov i j hij]
  have hmeanν : ∫ (x : Fin n → ℝ), (fun w : Fin n → ℝ ↦ w) x
      ∂((stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i :
        Measure (Fin n → ℝ)) = 0 := by
    rw [integral_map hgm2.aemeasurable
      ((by fun_prop : Measurable (fun w : Fin n → ℝ ↦ w))).aestronglyMeasurable]
    funext i
    have hv : ((∫ (x : ℝ × (Fin n → ℝ)) (i : Fin n), gaussianFactorVec (√r) x i
          ∂stdNormalFactors n) i
        = (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
            (∫ (x : ℝ × (Fin n → ℝ)) (i : Fin n), gaussianFactorVec (√r) x i
              ∂stdNormalFactors n)) := rfl
    have hmemB : MemLp (fun (x : ℝ × (Fin n → ℝ)) (i : Fin n) =>
        gaussianFactorVec (√r) x i) 2 (stdNormalFactors n) :=
      (IsGaussian.memLp_two_id (μ := (stdNormalFactors n).map fun z i ↦
        gaussianFactorVec (√r) z i)).comp_of_map hgm2.aemeasurable
    have hig : Integrable (fun (x : ℝ × (Fin n → ℝ)) (i : Fin n) =>
        gaussianFactorVec (√r) x i) (stdNormalFactors n) := MemLp.integrable (by norm_num) hmemB
    rw [hv, ← ContinuousLinearMap.integral_comp_comm
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) hig]
    exact integral_gaussianFactorVec hρIcc i
  refine IsGaussian.ext_covarianceBilinDual (μ := P)
    (ν := (stdNormalFactors n).map fun z i ↦ gaussianFactorVec (√r) z i)
    (by exact hmean.trans hmeanν.symm) ?_
  refine ContinuousLinearMap.ext fun L ↦ ContinuousLinearMap.ext fun L' ↦ ?_
  rw [covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id,
    covarianceBilinDual_eq_covariance IsGaussian.memLp_two_id, cov_dual_eq_coordSum,
    cov_dual_eq_coordSum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hcovν i j]

end MathFin


