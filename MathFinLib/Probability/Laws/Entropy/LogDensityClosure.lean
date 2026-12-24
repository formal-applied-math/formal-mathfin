/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Laws.Entropy.MomentConstraints
import MathFinLib.Probability.Analysis.L1Dual

/-!
# The entropy projection under infinitely many constraints

Let `Q` have the least entropy with respect to a probability `R` among the laws under which each of
the functions `u i` has the mean zero. For finitely many functions with exponential moments the
logarithm of the density `dQ/dR` is a constant plus a linear combination of the `u i`. The module
treats an arbitrary family, which may be uncountable.

* The logarithm of the density is the least entropy plus a limit in `L¹(Q)` of linear combinations
  of the `u i`. For this the `u i` need no exponential moments.
* If the `u i` have all exponential moments, countably many of the constraints determine `Q`.
* If in addition `Q` is equivalent to `R`, the infimum of `∫ exp g ∂R` over the linear combinations
  `g` of the `u i` is `exp (-H(Q|R))`.

In a market the `u i` are gains from trade. The limit of gains is the gain of one strategy if the
gains are closed, and the last statement is the duality between exponential utility and entropy.

**The log-density.** The proof varies the law. If `Z` is bounded and `Q`-orthogonal to all `u i` and
to the constants, then for small `ε` the laws with the densities `1 + ε Z` and `1 - ε Z` with
respect to `Q` satisfy the constraints and have finite entropy. The mean of `log (dQ/dR)` under each
of them is at least its mean under `Q`, so `log (dQ/dR)` is orthogonal to `Z`. By the theorem of
Hahn and Banach a function which is orthogonal to the bounded annihilator of a linear space lies in
the closure of this space in `L¹(Q)` (`exists_tendsto_integral_abs_sub_of_annihilator`).

**Countably many constraints.** The least entropy under the constraints of a countable subset grows
with the subset, and is largest for some countable subset. A further constraint does not change the
law for this subset, since that law is unique, so it satisfies all constraints.

## Main results

* `IsMinEntropy.integral_mul_llr`: the variation of the entropy at its minimum.
* `IsMinEntropy.exists_tendsto_integral_abs_llr_sub`: the log-density is the least entropy plus a
  limit in `L¹(Q)` of linear combinations of the constraint functions.
* `IsMinEntropy.exists_countable`: countably many constraints suffice.
* `IsMinEntropy.isGLB_integral_exp`: the least entropy as an infimum of exponential moments.

## References

* [I. Csiszár, *I-divergence geometry of probability distributions and minimization
  problems*][Csiszar1975], Section 3

## Tags

relative entropy, entropy projection, I-projection, exponential family, Hahn–Banach theorem,
annihilator, duality, MSC 94A17, MSC 46E30
-/

@[expose] public section

open MeasureTheory InformationTheory Filter Topology
open scoped ENNReal

namespace MathFinLib

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {Q R : Measure Ω}

namespace IsMinEntropy

variable [IsProbabilityMeasure R] {u : ι → Ω → ℝ} {s : Set ι}

/-- **The variation of the entropy at its minimum.** Let `Q` have the least entropy with respect to
a probability `R` among the laws which integrate each `u i`, `i ∈ s`, to zero. If `Z` is almost
everywhere strongly measurable, `|Z| ≤ 1` and `Z` is `Q`-orthogonal to these `u i`, then
`∫ Z log (dQ/dR) ∂Q` is the mean of `Z` times the least entropy. -/
theorem integral_mul_llr (h : IsMinEntropy (momentLaws u s) R Q) {Z : Ω → ℝ}
    (hZ : AEStronglyMeasurable Z Q) (hZ1 : ∀ᵐ ω ∂Q, |Z ω| ≤ 1)
    (h0 : ∀ i ∈ s, ∫ ω, Z ω * u i ω ∂Q = 0) :
    ∫ ω, Z ω * llr Q R ω ∂Q = (∫ ω, Z ω ∂Q) * (klDiv Q R).toReal := by
  have hQ := h.mem.1
  have hconv := convex_momentLaws u s
  have hl : Integrable (llr Q R) Q := h.integrable_llr hconv h.mem h.klDiv_ne_top
  have hlm : ∫ ω, llr Q R ω ∂Q = (klDiv Q R).toReal := by
    rw [toReal_klDiv_of_measure_eq h.ac (by rw [measure_univ, measure_univ])]
  have hZi : Integrable Z Q := .of_bound hZ 1 (by simpa only [Real.norm_eq_abs] using hZ1)
  set b := ∫ ω, Z ω ∂Q with hb
  have hb1 : |b| ≤ 1 := by
    have h1 := norm_integral_le_of_norm_le_const (μ := Q) (f := Z) (C := 1)
      (by simpa only [Real.norm_eq_abs] using hZ1)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using h1
  -- in both directions `± (Z - b) / 4` the mean of the log-density does not decrease
  have key (c : ℝ) (hc : |c| = 1 / 4) : 0 ≤ c * ∫ ω, (Z ω - b) * llr Q R ω ∂Q := by
    set D : Ω → ℝ := fun ω ↦ 1 + c * (Z ω - b) with hD
    have hDm : AEStronglyMeasurable D Q :=
      aestronglyMeasurable_const.add ((hZ.sub aestronglyMeasurable_const).const_mul c)
    have hD1 : ∀ᵐ ω ∂Q, 0 ≤ D ω ∧ D ω ≤ 2 := by
      filter_upwards [hZ1] with ω hω
      have h1 : |c * (Z ω - b)| ≤ 1 / 2 := by
        rw [abs_mul, hc]
        linarith [abs_sub (Z ω) b]
      have h2 := abs_le.1 h1
      constructor <;> simp only [hD] <;> linarith
    have hDi : Integrable D Q :=
      (integrable_const 1).add ((hZi.sub (integrable_const b)).const_mul c)
    set Q' := Q.withDensity fun ω ↦ ENNReal.ofReal (D ω) with hQ'
    have hi {k : Ω → ℝ} (hk : Integrable k Q) : Integrable k Q' ∧
        ∫ ω, k ω ∂Q' = ∫ ω, k ω ∂Q + c * ∫ ω, (Z ω - b) * k ω ∂Q := by
      have hZk : Integrable (fun ω ↦ (Z ω - b) * k ω) Q :=
        hk.bdd_mul (hZ.sub aestronglyMeasurable_const) (c := 2) (by
          filter_upwards [hZ1] with ω hω
          rw [Real.norm_eq_abs]
          linarith [abs_sub (Z ω) b])
      have e : (fun ω ↦ (ENNReal.ofReal (D ω)).toReal • k ω)
          =ᵐ[Q] fun ω ↦ k ω + c * ((Z ω - b) * k ω) := by
        filter_upwards [hD1] with ω hω
        rw [ENNReal.toReal_ofReal hω.1, smul_eq_mul]
        simp only [hD]
        ring
      have hDa : AEMeasurable (fun ω ↦ ENNReal.ofReal (D ω)) Q := hDm.aemeasurable.ennreal_ofReal
      have hDt : ∀ᵐ ω ∂Q, ENNReal.ofReal (D ω) < ∞ := .of_forall fun _ ↦ ENNReal.ofReal_lt_top
      refine ⟨(integrable_withDensity_iff_integrable_smul₀' hDa hDt).2
        ((integrable_congr e).2 (hk.add (hZk.const_mul c))), ?_⟩
      rw [integral_withDensity_eq_integral_toReal_smul₀ hDa hDt, integral_congr_ae e,
        integral_add hk (hZk.const_mul c), integral_const_mul]
    have hZb : ∫ ω, (Z ω - b) ∂Q = 0 := by
      rw [integral_sub hZi (integrable_const b), integral_const, probReal_univ, one_smul, ← hb,
        sub_self]
    have hDI : ∫ ω, D ω ∂Q = 1 := by
      have h1 : ∫ ω, D ω ∂Q = ∫ _, (1 : ℝ) ∂Q + ∫ ω, c * (Z ω - b) ∂Q :=
        integral_add (integrable_const 1) ((hZi.sub (integrable_const b)).const_mul c)
      rw [h1, integral_const_mul, hZb, integral_const, probReal_univ, one_smul, mul_zero, add_zero]
    have hP : IsProbabilityMeasure Q' := ⟨by
      rw [hQ', withDensity_apply _ .univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hDi (hD1.mono fun _ h ↦ h.1), hDI,
        ENNReal.ofReal_one]⟩
    have hle : Q' ≤ ENNReal.ofReal 2 • Q := by
      rw [← withDensity_const]
      exact withDensity_mono (hD1.mono fun ω hω ↦ ENNReal.ofReal_le_ofReal hω.2)
    have hmem : Q' ∈ momentLaws u s := ⟨hP, fun i hi' ↦ by
      obtain ⟨hui, hu0⟩ := h.mem.2 i hi'
      refine ⟨(hi hui).1, ?_⟩
      have hZu : Integrable (fun ω ↦ Z ω * u i ω) Q := hui.bdd_mul hZ (c := 1)
        (by simpa only [Real.norm_eq_abs] using hZ1)
      rw [(hi hui).2, hu0]
      simp only [sub_mul]
      rw [integral_sub hZu (hui.const_mul b), integral_const_mul, h0 i hi', hu0]
      ring⟩
    have h1 := h.toReal_klDiv_le_integral_llr hconv hmem
      (klDiv_ne_top_of_le_smul hle h.klDiv_ne_top)
    rw [(hi hl).2, hlm] at h1
    linarith
  have h1 := key (1 / 4) (by norm_num)
  have h2 := key (-(1 / 4)) (by norm_num)
  have hZl : Integrable (fun ω ↦ Z ω * llr Q R ω) Q := hl.bdd_mul hZ (c := 1)
    (by simpa only [Real.norm_eq_abs] using hZ1)
  have h3 : ∫ ω, (Z ω - b) * llr Q R ω ∂Q = 0 := by linarith
  simp only [sub_mul] at h3
  rw [integral_sub hZl (hl.const_mul b), integral_const_mul, hlm] at h3
  linarith

/-- **The log-density of the entropy projection.** Let `Q` have the least entropy with respect to a
probability `R` among the laws which integrate each `u i`, `i ∈ s`, to zero. Then `log (dQ/dR)` is
the least entropy plus a limit in `L¹(Q)` of linear combinations of these `u i`. -/
theorem exists_tendsto_integral_abs_llr_sub (h : IsMinEntropy (momentLaws u s) R Q) :
    ∃ g : ℕ → Ω → ℝ, (∀ n, g n ∈ Submodule.span ℝ (u '' s)) ∧
      Tendsto (fun n ↦ ∫ ω, |llr Q R ω - (klDiv Q R).toReal - g n ω| ∂Q) atTop (𝓝 0) := by
  have hQ := h.mem.1
  have hl : Integrable (llr Q R) Q :=
    h.integrable_llr (convex_momentLaws u s) h.mem h.klDiv_ne_top
  refine exists_tendsto_integral_abs_sub_of_annihilator
    (fun g hg ↦ (integrable_and_integral_eq_zero_of_mem_span h.mem hg).1)
    (hl.sub (integrable_const _)) fun Z hZ hZ1 h0 ↦ ?_
  have hZl : Integrable (fun ω ↦ Z ω * llr Q R ω) Q := hl.bdd_mul hZ (c := 1)
    (by simpa only [Real.norm_eq_abs] using hZ1)
  have hZi : Integrable Z Q := .of_bound hZ 1 (by simpa only [Real.norm_eq_abs] using hZ1)
  simp only [mul_sub]
  rw [integral_sub hZl (hZi.mul_const _), integral_mul_const, h.integral_mul_llr hZ hZ1
    fun i hi ↦ h0 _ (Submodule.subset_span (Set.mem_image_of_mem u hi)), sub_self]

/-! ### Countably many constraints suffice -/

/-- **Countably many constraints determine the law of least entropy.** Let the constraint functions
`u i`, `i ∈ s`, have all exponential moments under the probability `R`, and let `Q` have the least
entropy among the laws which integrate each of them to zero. The set `s` may be uncountable. Then
`Q` has the least entropy already under the constraints of a countable subset. -/
theorem exists_countable (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * u i ω)) R)
    (h : IsMinEntropy (momentLaws u s) R Q) :
    ∃ t ⊆ s, t.Countable ∧ IsMinEntropy (momentLaws u t) R Q := by
  -- the law of least entropy for each subset
  have hex (t : Set ι) (ht : t ⊆ s) : ∃! Q', IsMinEntropy (momentLaws u t) R Q' :=
    existsUnique_isMinEntropy_momentLaws (fun i hi ↦ hexp i (ht hi))
      ⟨Q, momentLaws_anti ht h.mem, h.klDiv_ne_top⟩
  let E (t : Set ι) : ℝ≥0∞ := ⨅ Q' ∈ momentLaws u t, klDiv Q' R
  have hE {t : Set ι} {Q' : Measure Ω} (hQ' : IsMinEntropy (momentLaws u t) R Q') :
      E t = klDiv Q' R :=
    le_antisymm (iInf₂_le Q' hQ'.mem) (le_iInf₂ hQ'.klDiv_le)
  have hmono {t t' : Set ι} (ht : t ⊆ t') : E t ≤ E t' :=
    le_iInf₂ fun Q' hQ' ↦ iInf₂_le Q' (momentLaws_anti ht hQ')
  -- a countable subset for which it is largest
  let 𝒞 : Set (Set ι) := {t | t ⊆ s ∧ t.Countable}
  obtain ⟨x, -, hx, hxm⟩ := exists_seq_tendsto_sSup (S := E '' 𝒞)
    ⟨_, ∅, ⟨Set.empty_subset _, Set.countable_empty⟩, rfl⟩ (OrderTop.bddAbove _)
  choose C hC hCx using hxm
  have hUs : ⋃ n, C n ⊆ s := Set.iUnion_subset fun n ↦ (hC n).1
  have hUc : (⋃ n, C n).Countable := Set.countable_iUnion fun n ↦ (hC n).2
  have hmax (t : Set ι) (ht : t ∈ 𝒞) : E t ≤ E (⋃ n, C n) :=
    (le_sSup (Set.mem_image_of_mem E ht)).trans (le_of_tendsto' hx fun n ↦
      hCx n ▸ hmono (Set.subset_iUnion C n))
  obtain ⟨Q₁, hQ₁, huniq⟩ := hex _ hUs
  -- a further constraint does not change the law
  have hmem : Q₁ ∈ momentLaws u s := by
    refine ⟨hQ₁.mem.1, fun i hi ↦ ?_⟩
    have hins : insert i (⋃ n, C n) ⊆ s := Set.insert_subset hi hUs
    obtain ⟨Q₂, hQ₂, -⟩ := hex _ hins
    have h2 : IsMinEntropy (momentLaws u (⋃ n, C n)) R Q₂ :=
      ⟨momentLaws_anti (Set.subset_insert _ _) hQ₂.mem, hQ₂.klDiv_ne_top, fun Q' hQ' ↦ by
        rw [← hE hQ₂]
        exact (hmax _ ⟨hins, hUc.insert i⟩).trans (iInf₂_le Q' hQ')⟩
    exact huniq _ h2 ▸ hQ₂.mem.2 i (Set.mem_insert _ _)
  have h1 : IsMinEntropy (momentLaws u s) R Q₁ :=
    ⟨hmem, hQ₁.klDiv_ne_top, fun Q' hQ' ↦ hQ₁.klDiv_le _ (momentLaws_anti hUs hQ')⟩
  exact ⟨_, hUs, hUc, (hex s subset_rfl).unique h h1 ▸ hQ₁⟩

/-- **The least entropy as an infimum of exponential moments.** Let the constraint functions `u i`,
`i ∈ s`, have all exponential moments under the probability `R`, and let `Q` have the least entropy
among the laws which integrate each of them to zero. If `R ≪ Q`, then `exp (-H(Q|R))` is the
infimum of `∫ exp g ∂R` over the linear combinations `g` of the `u i`. No single `g` need attain it
if `s` is infinite. -/
theorem isGLB_integral_exp (hexp : ∀ i ∈ s, ∀ t : ℝ, Integrable (fun ω ↦ Real.exp (t * u i ω)) R)
    (h : IsMinEntropy (momentLaws u s) R Q) (hRQ : R ≪ Q) :
    IsGLB ((fun g : Ω → ℝ ↦ ∫ ω, Real.exp (g ω) ∂R) '' (Submodule.span ℝ (u '' s)))
      (Real.exp (-(klDiv Q R).toReal)) := by
  have := h.mem.1
  have hspan {g : Ω → ℝ} (hg : g ∈ Submodule.span ℝ (u '' s)) :
      Integrable (fun ω ↦ Real.exp (g ω)) R := by
    simpa only [one_mul] using integrable_exp_mul_of_mem_span
      (by rintro _ ⟨i, hi, rfl⟩; exact hexp i hi) hg 1
  constructor
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hi, h0⟩ := integrable_and_integral_eq_zero_of_mem_span h.mem hg
    have h1 := integral_le_toReal_klDiv_add_log h.klDiv_ne_top hi (hspan hg)
    rw [h0] at h1
    refine (Real.le_log_iff_exp_le (integral_exp_pos (hspan hg))).1 ?_
    linarith
  · intro b hbd
    obtain ⟨t, hts, htc, hQt⟩ := h.exists_countable hexp
    have : Countable t := htc.to_subtype
    -- the constraints of the countable subset, indexed by themselves
    have e : momentLaws (fun i : t ↦ u i) Set.univ = momentLaws u t := by
      ext Q'
      simp [momentLaws]
    have hexp' (i : t) (a : ℝ) := hexp i (hts i.2) a
    obtain ⟨F, hF, hFt⟩ := exists_seq_monotone_tendsto_atTop_atTop (Finset t)
    have hcov (i : t) : ∃ n, i ∈ F n :=
      ((hFt.eventually (eventually_ge_atTop {i})).exists).imp fun n hn ↦
        Finset.singleton_subset_iff.1 hn
    have hfit (n : ℕ) := exists_isEntropyFit (Q := Q) (u := fun i : t ↦ u i) (s := F n)
      (fun i _ ↦ hexp' i) (momentLaws_anti (Set.subset_univ _) (e ▸ hQt.mem)) h.klDiv_ne_top hRQ
    choose φ d hφ using hfit
    have hlim := tendsto_toReal_klDiv_of_isEntropyFit hφ hF hcov hexp' (e ▸ hQt)
    refine ge_of_tendsto' ((Real.continuous_exp.tendsto _).comp hlim.neg) fun n ↦ ?_
    obtain ⟨c, hc⟩ := (hφ n).exists_eq_sum
    have hmem : (∑ i ∈ F n, c i • u i) ∈ Submodule.span ℝ (u '' s) :=
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_image_of_mem u (hts i.2)))
    refine (hbd ⟨_, hmem, rfl⟩).trans_eq ?_
    have h1 := (hφ n).integral_exp
    simp only [hc, Real.exp_add, integral_const_mul] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Real.exp_neg]
    exact eq_inv_of_mul_eq_one_right h1

end IsMinEntropy

end MathFinLib
