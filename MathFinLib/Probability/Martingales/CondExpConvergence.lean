/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Init
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Martingale.Basic

/-!
# Sequences of conditional expectations

Facts about conditional expectations along a sequence. If nonnegative integrable random
variables have conditional expectations, given one fixed σ-algebra, that tend to zero almost
surely, then the variables tend to zero in measure. For a real supermartingale, the conditional
expectations of its later values given the information at a fixed date are almost surely
nonincreasing in the later date. A supermartingale whose time runs backwards is uniformly integrable
if its expectations are bounded above; for a martingale this is the uniform integrability of
conditional expectations.

## Main results

* `tendstoInMeasure_of_condExp_zero`: almost sure vanishing of conditional expectations of
  nonnegative variables implies convergence to zero in measure.
* `condExp_antitone_of_supermartingale`: `n ↦ μ[Y (t + n) | ℱ t]` is almost surely antitone.
* `condExp_le_of_setIntegral_le`: a bound for a conditional expectation from bounds for integrals.
* `uniformIntegrable_of_reverse_supermartingale`: a reverse supermartingale with bounded
  expectations is uniformly integrable.
* `exists_subseq_tendsto_ae_condExp_iInf`: conditional expectations along a decreasing sequence
  of σ-algebras converge almost surely along a subsequence.

## References

* [P. Billingsley, *Probability and Measure*][Billingsley1995], §16 and §34.
* [C. Dellacherie and P.-A. Meyer, *Probabilities and Potential B*][DellacherieMeyer1982],
  Chapter V

## Tags

conditional expectation, convergence in measure, supermartingale, reverse supermartingale,
uniform integrability, MSC 60G42
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory Filter
open scoped Topology ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- Nonnegative integrable variables whose conditional expectations given a fixed σ-algebra
tend to zero almost surely tend to zero in measure. -/
theorem tendstoInMeasure_of_condExp_zero [IsFiniteMeasure μ] {m₀ : MeasurableSpace Ω}
    (hm₀ : m₀ ≤ mΩ) {X : ℕ → Ω → ℝ} (hX : ∀ n, Integrable (X n) μ)
    (hnn : ∀ n, 0 ≤ᵐ[μ] X n)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ μ[X n | m₀] ω) atTop (𝓝 0)) :
    TendstoInMeasure μ X atTop (0 : Ω → ℝ) := by
  let Z (n : ℕ) (ω : Ω) := min (X n ω) 1
  let G (n : ℕ) (ω : Ω) := min (μ[X n | m₀] ω) 1
  have hZi (n : ℕ) : Integrable (Z n) μ := (hX n).inf (integrable_const 1)
  have hZnn (n : ℕ) : 0 ≤ᵐ[μ] Z n :=
    (hnn n).mono fun _ hx ↦ le_min hx zero_le_one
  have hGnn (n : ℕ) : 0 ≤ᵐ[μ] G n :=
    (condExp_nonneg (m := m₀) (hnn n)).mono fun _ hx ↦ le_min hx zero_le_one
  have hGi (n : ℕ) : Integrable (G n) μ := integrable_condExp.inf (integrable_const 1)
  have hGiLim : Tendsto (fun n ↦ ∫ ω, G n ω ∂μ) atTop (𝓝 0) := by
    simpa only [Pi.zero_apply, integral_zero] using tendsto_integral_of_dominated_convergence
      (μ := μ) (F := G) (f := (0 : Ω → ℝ)) (fun _ ↦ 1)
      (fun n ↦ (hGi n).aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ (hGnn n).mono fun ω hω ↦ by rw [Real.norm_of_nonneg hω]; exact min_le_right _ _)
      (hlim.mono fun ω hω ↦ by
        change Tendsto (fun n ↦ min (μ[X n | m₀] ω) 1) atTop (𝓝 0)
        simpa only [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1)] using
          hω.min (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 1)))
  have hZiLim : Tendsto (fun n ↦ ∫ ω, Z n ω ∂μ) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hGiLim
    · exact fun n ↦ integral_nonneg_of_ae (hZnn n)
    · intro n
      change (∫ ω, Z n ω ∂μ) ≤ ∫ ω, G n ω ∂μ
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
  have hU : Tendsto (fun n ↦ (∫ ω, Z n ω ∂μ) / min ε 1) atTop (𝓝 0) := by
    simpa only [zero_div] using hZiLim.div_const (min ε 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hU (fun _ ↦ by positivity)
  intro n
  calc
    _ ≤ μ.real {ω | min ε 1 ≤ Z n ω} := by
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

/-- The conditional expectations of the later values of a real supermartingale, given the
information at date `t`, are almost surely antitone in the later date. -/
theorem condExp_antitone_of_supermartingale {ℱ : Filtration ℕ mΩ} [SigmaFiniteFiltration μ ℱ]
    {Y : ℕ → Ω → ℝ} (hY : Supermartingale Y ℱ μ) (t : ℕ) :
    ∀ᵐ ω ∂μ, Antitone (fun n ↦ μ[Y (t + n) | ℱ t] ω) := by
  have h (n : ℕ) :
      μ[Y (t + (n + 1)) | ℱ t] ≤ᵐ[μ] μ[Y (t + n) | ℱ t] := by
    have hs := hY.condExp_ae_le (Nat.add_le_add_left (Nat.le_succ n) t)
    have htower : μ[μ[Y (t + (n + 1)) | ℱ (t + n)] | ℱ t] =ᵐ[μ]
        μ[Y (t + (n + 1)) | ℱ t] :=
      condExp_condExp_of_le (ℱ.mono (Nat.le_add_right t n)) (ℱ.le (t + n))
    exact htower.symm.le.trans (condExp_mono integrable_condExp (hY.integrable _) hs)
  filter_upwards [ae_all_iff.2 h] with ω hω
  exact antitone_nat_of_succ_le hω

/-! ### Reverse supermartingales -/

section Reverse

variable {P : Measure Ω} [IsFiniteMeasure P]

/-- A conditional expectation lies below `Y` if the integrals over the events of `m` do. -/
theorem condExp_le_of_setIntegral_le {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hX : Integrable X P) (hY : Integrable Y P)
    (hYm : AEStronglyMeasurable[m] Y P)
    (h : ∀ E, MeasurableSet[m] E → ∫ ω in E, X ω ∂P ≤ ∫ ω in E, Y ω ∂P) :
    P[X | m] ≤ᵐ[P] Y := by
  obtain ⟨g, hg, hYg⟩ := hYm
  have hgi : Integrable g P := hY.congr hYg
  refine (ae_le_of_ae_le_trim (hm := hm) ?_).trans hYg.symm.le
  refine ae_le_of_forall_setIntegral_le (integrable_condExp.trim hm stronglyMeasurable_condExp)
    (hgi.trim hm hg) fun E hE _ ↦ ?_
  rw [← setIntegral_trim hm stronglyMeasurable_condExp hE, ← setIntegral_trim hm hg hE,
    setIntegral_condExp hm hX hE, ← integral_congr_ae (ae_restrict_of_ae hYg)]
  exact h E hE

/-- The part of `Y` above `E[X | m] ≤ Y` has the norm `E[Y] - E[X]` in `L¹`. -/
theorem eLpNorm_sub_condExp_le {m : MeasurableSpace Ω}
    (hm : m ≤ mΩ) {X Y : Ω → ℝ} (hY : Integrable Y P)
    (h : P[X | m] ≤ᵐ[P] Y) :
    eLpNorm (Y - P[X | m]) 1 P ≤ ENNReal.ofReal (∫ ω, Y ω ∂P - ∫ ω, X ω ∂P) := by
  have hi : Integrable (Y - P[X | m]) P := hY.sub integrable_condExp
  rw [eLpNorm_one_eq_lintegral_eNorm hi.1, ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  calc ∫ ω, ‖(Y - P[X | m]) ω‖ ∂P = ∫ ω, (Y ω - P[X | m] ω) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h] with ω hω
        exact Real.norm_of_nonneg (sub_nonneg.2 hω)
    _ = ∫ ω, Y ω ∂P - ∫ ω, X ω ∂P := by
        rw [integral_sub hY integrable_condExp, integral_condExp hm]

/-- **A reverse supermartingale with bounded expectations is uniformly integrable.** Let
`E[Z n | 𝓜 k] ≤ Z k` for `n ≤ k`, so that time runs backwards and the expectations increase with
`k`. Then `Z k` is `E[Z N | 𝓜 k]` plus a nonnegative variable with expectation `E[Z k] - E[Z N]`,
and this is small for `k ≥ N` if `N` is large. -/
theorem uniformIntegrable_of_reverse_supermartingale {𝓜 : ℕ → MeasurableSpace Ω}
    (hle : ∀ n, 𝓜 n ≤ mΩ) {Z : ℕ → Ω → ℝ}
    (hZ : ∀ n, Integrable (Z n) P)
    (hsup : ∀ n k, n ≤ k → P[Z n | 𝓜 k] ≤ᵐ[P] Z k)
    (hbdd : BddAbove (Set.range fun n ↦ ∫ ω, Z n ω ∂P)) :
    UniformIntegrable Z 1 P := by
  set S : ℝ := ⨆ n, ∫ ω, Z n ω ∂P with hS
  have hD (n k : ℕ) (hnk : n ≤ k) :
      eLpNorm (Z k - P[Z n | 𝓜 k]) 1 P ≤ ENNReal.ofReal (S - ∫ ω, Z n ω ∂P) :=
    (eLpNorm_sub_condExp_le (hle k) (hZ k) (hsup n k hnk)).trans
      (ENNReal.ofReal_le_ofReal (sub_le_sub_right (le_ciSup hbdd k) _))
  have hadd (n k : ℕ) : Z k = P[Z n | 𝓜 k] + (Z k - P[Z n | 𝓜 k]) := by abel
  refine ⟨unifIntegrable_iff.2 fun ε hε ↦ ?_, ?_⟩
  · -- `E[Z N]` is close to the supremum of the expectations
    obtain ⟨N, hN⟩ : ∃ N, ENNReal.ofReal (S - ∫ ω, Z N ω ∂P) ≤ ε / 2 := by
      rcases eq_or_ne ε ⊤ with rfl | hε'
      · exact ⟨0, le_top.trans_eq (ENNReal.top_div_of_ne_top ENNReal.ofNat_ne_top).symm⟩
      have hε2 : 0 < (ε / 2).toReal := ENNReal.toReal_pos (ENNReal.half_pos hε.ne').ne'
        (ENNReal.div_ne_top hε' two_ne_zero)
      obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup (sub_lt_self S hε2)
      exact ⟨N, ENNReal.ofReal_le_of_le_toReal (by linarith)⟩
    obtain ⟨δ, hδ, h1⟩ := unifIntegrable_iff.1
      ((hZ N).uniformIntegrable_condExp hle).unifIntegrable (ε / 2) (ENNReal.half_pos hε.ne')
    obtain ⟨δ', hδ', h2⟩ := unifIntegrable_iff.1 (unifIntegrable_finite (ι := Fin N) le_rfl
      ENNReal.one_ne_top fun n ↦ memLp_one_iff_integrable.2 (hZ n)) ε hε
    refine ⟨min δ δ', lt_min hδ hδ', fun k s hs ↦ ?_⟩
    rcases lt_or_ge k N with hk | hk
    · exact h2 ⟨k, hk⟩ s (hs.trans (min_le_right _ _))
    · calc eLpNorm (Z k) 1 (P.restrict s)
          = eLpNorm (P[Z N | 𝓜 k] + (Z k - P[Z N | 𝓜 k])) 1 (P.restrict s) := by rw [← hadd]
        _ ≤ eLpNorm (P[Z N | 𝓜 k]) 1 (P.restrict s) +
              eLpNorm (Z k - P[Z N | 𝓜 k]) 1 (P.restrict s) := eLpNorm_add_le le_rfl
        _ ≤ ε / 2 + ε / 2 := add_le_add (h1 k s (hs.trans (min_le_left _ _)))
              ((eLpNorm_restrict_le _ _ _ _).trans ((hD N k hk).trans hN))
        _ = ε := ENNReal.add_halves ε
  · refine (iSup_le fun k ↦ ?_).trans_lt (ENNReal.add_lt_top.2
      ⟨(memLp_one_iff_integrable.2 (hZ 0)).eLpNorm_lt_top,
        ENNReal.ofReal_lt_top (r := S - ∫ ω, Z 0 ω ∂P)⟩)
    calc eLpNorm (Z k) 1 P
        = eLpNorm (P[Z 0 | 𝓜 k] + (Z k - P[Z 0 | 𝓜 k])) 1 P := by rw [← hadd]
      _ ≤ eLpNorm (P[Z 0 | 𝓜 k]) 1 P + eLpNorm (Z k - P[Z 0 | 𝓜 k]) 1 P :=
          eLpNorm_add_le le_rfl
      _ ≤ _ := add_le_add (eLpNorm_condExp_le_eLpNorm _ le_rfl) (hD 0 k k.zero_le)

end Reverse

/-- **Backward martingale convergence**, along a subsequence: for a bounded `U` and decreasing
σ-algebras `𝓜 n`, the conditional expectations `P[U | 𝓜 n]` approach `P[U | ⨅ n, 𝓜 n]`. -/
theorem exists_subseq_tendsto_ae_condExp_iInf {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {𝓜 : ℕ → MeasurableSpace Ω} (h𝓜 : Antitone 𝓜)
    (hle : ∀ n, 𝓜 n ≤ mΩ) {U : Ω → ℝ} (hU : StronglyMeasurable U) {C : ℝ}
    (hb : ∀ ω, |U ω| ≤ C) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧
      ∀ᵐ ω ∂P, Tendsto (fun k ↦ P[U | 𝓜 (ns k)] ω) atTop (𝓝 (P[U | ⨅ n, 𝓜 n] ω)) := by
  set Z : ℕ → Ω → ℝ := fun n ↦ P[U | 𝓜 n]
  have hZb (n : ℕ) : ∀ᵐ ω ∂P, |Z n ω| ≤ C.toNNReal :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall fun ω ↦ (hb ω).trans (Real.le_coe_toNNReal C))
  have hZm (n : ℕ) : AEStronglyMeasurable (Z n) P :=
    (stronglyMeasurable_condExp.mono (hle n)).aestronglyMeasurable
  have hZ (n : ℕ) : MemLp (Z n) 2 P := MemLp.of_bound (hZm n) _ (hZb n)
  have hmul (n k : ℕ) : Integrable (fun ω ↦ Z n ω * Z k ω) P := (hZ n).integrable_mul (hZ k)
  set a : ℕ → ℝ := fun n ↦ ∫ ω, Z n ω * Z n ω ∂P
  have hdist {n k : ℕ} (hnk : n ≤ k) : ∫ ω, (Z n ω - Z k ω) * (Z n ω - Z k ω) ∂P = a n - a k := by
    have hcross : ∫ ω, Z k ω * Z n ω ∂P = a k := by
      rw [← integral_condExp (hle k)]
      refine integral_congr_ae ?_
      filter_upwards [condExp_mul_of_stronglyMeasurable_left (μ := P) (m := 𝓜 k)
        (f := Z k) (g := Z n) stronglyMeasurable_condExp (hmul k n)
        ((hZ n).integrable one_le_two),
        condExp_condExp_of_le (μ := P) (f := U) (h𝓜 hnk) (hle n)] with ω h1 h2
      exact h1.trans (congrArg (Z k ω * ·) h2)
    have e : (fun ω ↦ (Z n ω - Z k ω) * (Z n ω - Z k ω))
        = fun ω ↦ Z n ω * Z n ω - 2 * (Z k ω * Z n ω) + Z k ω * Z k ω := by
      ext ω; ring
    rw [e, integral_add, integral_sub, integral_const_mul, hcross]
    · ring
    exacts [hmul n n, (hmul k n).const_mul 2, (hmul n n).sub ((hmul k n).const_mul 2), hmul k k]
  have ha : Antitone a := fun n k hnk ↦ sub_nonneg.1 <|
    (hdist hnk) ▸ integral_nonneg fun ω ↦ mul_self_nonneg _
  have hlim : Tendsto a atTop (𝓝 (⨅ n, a n)) := tendsto_atTop_ciInf ha
    ⟨0, Set.forall_mem_range.2 fun n ↦ integral_nonneg fun ω ↦ mul_self_nonneg _⟩
  set f : ℕ → Lp ℝ 2 P := fun n ↦ (hZ n).toLp (Z n)
  have hf {n k : ℕ} (hnk : n ≤ k) : dist (f n) (f k) ^ 2 = a n - a k := by
    rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def, ← hdist hnk]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (f n) (f k), (hZ n).coeFn_toLp, (hZ k).coeFn_toLp]
      with ω h1 h2 h3
    simp only [f, RCLike.inner_apply, conj_trivial]
    rw [h1, Pi.sub_apply, h2, h3]
  have hcau : CauchySeq f := by
    refine Metric.cauchySeq_iff'.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds
      (lt_add_of_pos_right _ (pow_pos hε 2)))).exists
    refine ⟨N, fun n hn ↦ (sq_lt_sq₀ dist_nonneg hε.le).1 ?_⟩
    rw [dist_comm, hf hn]
    have : ⨅ n, a n ≤ a n :=
      ciInf_le ⟨0, Set.forall_mem_range.2 fun n ↦ integral_nonneg fun ω ↦ mul_self_nonneg _⟩ n
    linarith
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hcau
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hg).exists_seq_tendsto_ae
  have haeZ : ∀ᵐ ω ∂P, Tendsto (fun k ↦ Z (ns k) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hae, ae_all_iff.2 fun n ↦ (hZ n).coeFn_toLp] with ω h1 h2
    exact h1.congr fun k ↦ h2 (ns k)
  set V : Ω → ℝ := fun ω ↦ limsup (fun k ↦ Z (ns k) ω) atTop
  have hVg : V =ᵐ[P] g := haeZ.mono fun ω h ↦ h.limsup_eq
  have hVm : StronglyMeasurable[⨅ n, 𝓜 n] V := by
    refine Measurable.stronglyMeasurable fun s hs ↦ MeasurableSpace.measurableSet_iInf.2 fun N ↦ ?_
    have e : V = fun ω ↦ limsup (fun k ↦ Z (ns (k + N)) ω) atTop :=
      funext fun ω ↦ (limsup_nat_add (fun k ↦ Z (ns k) ω) N).symm
    have hN : Measurable[𝓜 N] V := by
      rw [e]
      let : MeasurableSpace Ω := 𝓜 N
      exact Measurable.limsup fun k ↦ stronglyMeasurable_condExp.measurable.mono
        (h𝓜 ((Nat.le_add_left N k).trans hns.le_apply)) le_rfl
    exact hN hs
  have hinf : ⨅ n, 𝓜 n ≤ mΩ := (iInf_le _ 0).trans (hle 0)
  have hUint : Integrable U P :=
    .of_bound hU.aestronglyMeasurable C (.of_forall hb)
  have hgint : Integrable g P := (Lp.memLp g).integrable one_le_two
  have hVU : V =ᵐ[P] P[U | ⨅ n, 𝓜 n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hinf hUint
      (fun _ _ _ ↦ (hgint.congr hVg.symm).integrableOn) (fun S hS _ ↦ ?_)
      hVm.aestronglyMeasurable
    have h1 : Tendsto (fun k ↦ ∫ ω in S, Z (ns k) ω ∂P) atTop (𝓝 (∫ ω in S, V ω ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (C.toNNReal : ℝ))
        (fun k ↦ (hZm (ns k)).restrict) (integrable_const _)
        (fun k ↦ ae_restrict_of_ae (hZb (ns k))) (ae_restrict_of_ae ?_)
      filter_upwards [haeZ, hVg] with ω h1 h2
      rwa [h2]
    have h2 (k : ℕ) : ∫ ω in S, Z (ns k) ω ∂P = ∫ ω in S, U ω ∂P :=
      setIntegral_condExp (hle _) hUint (MeasurableSpace.measurableSet_iInf.1 hS (ns k))
    exact tendsto_nhds_unique h1 (by simp only [h2, tendsto_const_nhds])
  refine ⟨ns, hns, ?_⟩
  filter_upwards [haeZ, hVg, hVU] with ω h1 h2 h3
  rwa [← h3, h2]

end MathFinLib
