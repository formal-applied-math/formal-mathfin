/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.LevyCharacterization
public import MathFinLib.Probability.Brownian.BrownianMartingale
public import MathFinLib.Probability.Martingales.BracketCompensator
public import MathFinLib.Probability.Martingales.MartingaleFrozen
public import MathFinLib.Probability.Brownian.Ito.ItoIntegralProcessLocalMartingaleGeneral

/-!
# The Itô integral of a unit integrand is a Brownian motion

Let `φ` be a predictable `L²` integrand on `[0, T]` with `φ² = 1` almost everywhere: a position
that is always one unit long or short, chosen from the past. Then the Itô integral `∫ φ dB` has a
version that is a Brownian motion on `[0, T]`: switching sides does not change the law of the gains.

This is Lévy's characterisation at work. The bracket of `∫ φ dB` is `∫ φ² ds = t`
(`BracketCompensator.condExp_sq_sub_bracket`). To meet the characterisation on the whole time axis,
the integral frozen at `T` is continued by the increments of `B`, `M_t = N_t + B_t − B_{t ∧ T}`,
where `N` is the continuous version of the integral: `M` and `M² − t` are martingales.

## Main results

* `MathFinLib.exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one`: there is a continuous
  process `W`, a filtered pre-Brownian motion for the null-augmented Brownian filtration, that is
  the Itô integral of `φ` almost surely at each `t ≤ T`.

## What is not here

`W` is one version of the integral, equal to it almost surely at each `t ≤ T`; after `T` it moves
as `B` does. The filtration is `augFiltration`, the natural filtration of `B` with the null sets,
and `B` is assumed to have every path continuous.

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 3.3.16
* [D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*][RevuzYor], Theorem IV.3.6

## Tags

Lévy characterisation, Itô integral, Brownian motion, quadratic variation, MSC 60H05, MSC 60J65
-/

@[expose] public section

open MathFinLib.ItoIntegralL2 (natFiltration)
open MathFinLib.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter Topology NNReal
open scoped NNReal ENNReal
open ItoIntegralL2 ItoIntegralCLM ItoIntegralProcessGeneral BracketCompensator PointwiseBracket
  ItoIntegralProcessLocalMartingaleGeneral ItoLocalMartingale

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {B : ℝ≥0 → Ω → ℝ}

/-- **The bracket of a unit integrand is the clock.** If `φ² = 1` for `ds ⊗ dμ` then almost surely
`⟨φ●B⟩_t = t` for `t ≤ T`. -/
theorem bracketProcess_ae_eq_of_sq_eq_one (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), φ z ^ 2 = 1) {t : ℝ≥0}
    (ht : t ≤ T) :
    bracketProcess (μ := μ) T hBmeas φ t =ᵐ[μ] fun _ ↦ (t : ℝ) := by
  have hswap : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T), φ (s, ω) ^ 2 = 1 :=
    Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)).quasiMeasurePreserving.ae
        (ae_of_ae_trim _ hφ))
  filter_upwards [hswap] with ω hω
  rw [bracketProcess_eq T hBmeas φ ht]
  change ∫ s in Set.Ioc (0 : ℝ≥0) t, φ (s, ω) ^ 2 ∂timeMeasure = (t : ℝ)
  rw [integral_congr_ae (g := fun _ ↦ (1 : ℝ))
    (ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht) hω)]
  simp [Measure.real, timeMeasure_Ioc]

/-- **The Itô integral of a unit integrand is a Brownian motion on `[0, T]`** (Lévy). Let `B` be a
Brownian motion with continuous paths and `φ` a predictable `L²` integrand on `[0, T]` with
`φ² = 1` for `ds ⊗ dμ`. There is a continuous `W`, a filtered pre-Brownian motion for the
null-augmented filtration of `B`, with `W_t = ∫₀^t φ dB` almost surely at each `t ≤ T`. -/
theorem exists_isFilteredPreBrownian_itoIntegral_of_sq_eq_one (hB : IsPreBrownianReal B μ)
    (T : ℝ≥0) (hBmeas : ∀ t, Measurable (B t))
    (hBcont : ∀ ω, Continuous fun t : ℝ≥0 ↦ B t ω)
    (φ : Lp ℝ 2 (trimMeasureT (μ := μ) T (natFiltration hBmeas)))
    (hφ : ∀ᵐ z ∂(trimMeasureT (μ := μ) T (natFiltration hBmeas)), φ z ^ 2 = 1) :
    ∃ W : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ W t ω) ∧
      IsFilteredPreBrownian W (augFiltration (μ := μ) hBmeas) μ ∧
      ∀ t ≤ T, W t =ᵐ[μ] itoProcessCLM hB T t hBmeas φ := by
  obtain ⟨X, hXae, hXc, -, hXm⟩ :=
    exists_continuous_localMartingale_modification hB T hBmeas hBcont φ
  set 𝓖 := augFiltration (μ := μ) hBmeas with h𝓖
  have : IsFilteredPreBrownian B (natFiltration hBmeas) μ := hB.isFilteredPreBrownian hBmeas
  have hac : μ ≪ μ := Measure.AbsolutelyContinuous.rfl
  have hBm : Martingale B 𝓖 μ := martingale_nullAugmentation_of_ac hac
    (IsPreBrownianReal.isMartingale B (natFiltration hBmeas) μ)
  have hBq : Martingale (fun t ω ↦ B t ω ^ 2 - (t : ℝ)) 𝓖 μ :=
    martingale_nullAugmentation_of_ac hac IsFilteredPreBrownian.squareSubTime_isMartingale
  have hB2 (t : ℝ≥0) : MemLp (B t) 2 μ := (hB.hasLaw_eval t).memLp (memLp_id_gaussianReal 2)
  have hX2 {t : ℝ≥0} (ht : t ≤ T) : MemLp (X t) 2 μ :=
    (Lp.memLp (itoProcessCLM hB T t hBmeas φ)).ae_eq (hXae t ht).symm
  -- conditioning on the augmented filtration is conditioning on the natural one
  have hsup {s : ℝ≥0} {f : Ω → ℝ} (hf : Integrable f μ) :
      μ[f | 𝓖 s] =ᵐ[μ] μ[f | natFiltration hBmeas s] :=
    condExp_sup_nulls ((natFiltration hBmeas).le s) hf
  -- the integral and its compensated square are martingales up to `T`
  have hN : Martingale (fun t ↦ X (min t T)) 𝓖 μ := by
    refine martingale_min_iff.2 ⟨fun t _ ↦ hXm t,
      fun t ht ↦ (hX2 ht).integrable one_le_two, fun s t hst ht ↦ ?_⟩
    refine (hXae s (hst.trans ht)).trans ?_
    refine (itoIntegralProcessGen_isMartingale hB T hBmeas φ hst).symm.trans ?_
    exact (condExp_congr_ae (hXae t ht).symm).trans
      (hsup ((hX2 ht).integrable one_le_two)).symm
  have hNq : Martingale (fun t ω ↦ X (min t T) ω ^ 2 - ((min t T : ℝ≥0) : ℝ)) 𝓖 μ := by
    have hq {t : ℝ≥0} (ht : t ≤ T) : (fun ω ↦ X t ω ^ 2 - (t : ℝ)) =ᵐ[μ] fun ω ↦
        (itoProcessCLM hB T t hBmeas φ ω) ^ 2 - bracketProcess (μ := μ) T hBmeas φ t ω := by
      filter_upwards [hXae t ht, bracketProcess_ae_eq_of_sq_eq_one T hBmeas φ hφ ht]
        with ω h1 h2
      rw [h1, h2]
    have hqi {t : ℝ≥0} (ht : t ≤ T) : Integrable (fun ω ↦ X t ω ^ 2 - (t : ℝ)) μ :=
      (hX2 ht).integrable_sq.sub (integrable_const _)
    refine martingale_min_iff (S := fun t ω ↦ X t ω ^ 2 - (t : ℝ)) |>.2
      ⟨fun t _ ↦ ((hXm t).pow 2).sub stronglyMeasurable_const, fun t ht ↦ hqi ht,
        fun s t hst ht ↦ ?_⟩
    refine (hq (hst.trans ht)).trans ?_
    refine (condExp_sq_sub_bracket hB T hBmeas φ hst ht).symm.trans ?_
    exact (condExp_congr_ae (hq ht).symm).trans (hsup (hqi ht)).symm
  -- the integral starts at `0`
  have hX0 : X 0 =ᵐ[μ] 0 := by
    refine (hXae 0 zero_le).trans ?_
    rw [itoProcessCLM_zero_time]
    exact Lp.coeFn_zero ℝ 2 μ
  -- continue by the increments of `B` after `T`
  set W : ℝ≥0 → Ω → ℝ := fun t ω ↦ X (min t T) ω - X 0 ω + (B t ω - B (min t T) ω) with hW
  have hWc (ω : Ω) : Continuous fun t ↦ W t ω := by
    have hmin : Continuous fun t : ℝ≥0 ↦ min t T := continuous_id.min continuous_const
    exact (((hXc ω).comp hmin).sub continuous_const).add
      ((hBcont ω).sub ((hBcont ω).comp hmin))
  have hWa : StronglyAdapted 𝓖 W := fun t ↦
    ((hN.stronglyAdapted t).sub ((hXm 0).mono (𝓖.mono zero_le))).add
      ((hBm.stronglyAdapted t).sub ((martingale_min_of_martingale hBm T).stronglyAdapted t))
  have hWae (t : ℝ≥0) : (fun ω ↦ X (min t T) ω + (B t ω - B (min t T) ω)) =ᵐ[μ] W t := by
    filter_upwards [hX0] with ω hω
    simp only [hW, hω, Pi.zero_apply, sub_zero]
  have hWm : Martingale W 𝓖 μ :=
    (hN.add (hBm.sub (martingale_min_of_martingale hBm T))).congr_ae hWa hWae
  have hcross : Martingale
      (fun t ω ↦ (X T ω - B T ω) * (B t ω - B (min t T) ω)) 𝓖 μ :=
    martingale_mul_sub_min hBm hB2 ((hXm T).sub (hBm.stronglyAdapted T))
      ((hX2 le_rfl).sub (hB2 T))
  have hWq : Martingale (fun t ω ↦ W t ω ^ 2 - (t : ℝ)) 𝓖 μ := by
    refine (((hNq.add hBq).sub (martingale_min_of_martingale hBq T)).add
      (hcross.add hcross)).congr_ae (fun t ↦ ((hWa t).pow 2).sub stronglyMeasurable_const)
      fun t ↦ ?_
    filter_upwards [hWae t] with ω hω
    have hx : (X T ω - B T ω) * (B t ω - B (min t T) ω)
        = (X (min t T) ω - B (min t T) ω) * (B t ω - B (min t T) ω) := by
      rcases le_total t T with h | h
      · simp [min_eq_left h]
      · rw [min_eq_right h]
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [← hω, hx]
    ring
  have hW0 (ω : Ω) : W 0 ω = 0 := by
    simp [hW]
  refine ⟨W, hWc, LevyCharacterization.isFilteredPreBrownian_of_localMartingale hWa hWc hW0
    (Martingale.IsLocalMartingale hWm fun ω ↦ (hWc ω).isCadlag)
    (Martingale.IsLocalMartingale hWq fun ω ↦
      (((hWc ω).pow 2).sub NNReal.continuous_coe).isCadlag), fun t ht ↦ ?_⟩
  filter_upwards [hWae t, hXae t ht] with ω h1 h2
  rw [← h1, min_eq_left ht, sub_self, add_zero, h2]

end MathFinLib
