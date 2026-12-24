/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Brownian.Ito.Filtered.LocalItoFormulaTime
public import MathFinLib.Probability.Martingales.BoundedLocalMartingale
public import MathFinLib.Probability.Analysis.TimeClamp

/-!
# The discounted solution of the pricing equation along a diffusion state

Let `Y = localState hB y a hL` be a state driven by a Brownian family, with continuous adapted
drift `a` and diffusion `b`, and let `u(t,x)` be `C^{1,2}` on the times before `τ`.  Suppose `u`
solves

`∂ₜu + ∑ᵢ aᵢ ∂ᵢu + ½ ∑ᵢₖ (∑ₘ bᵢₘ bₖₘ) ∂ᵢ∂ₖu - r u = 0`

along the state.  Then for `S < τ`, `S ≤ T`, the discounted value
`e^{-rt} u(t,Y_t) - u(0,y)`, frozen at `S`, has a version that is a continuous local martingale.
If `u` solves the equation before the horizon `T`, is bounded along the state there, and
`u(t,Y_t)` tends to `u(T,Y_T)` as `t` increases to `T`, then the discounted value frozen at `T`
has a version that is a continuous martingale, and `E[e^{-rT} u(T,Y_T)] = E[u(0,y)]`.

No derivative of `u` is asked at the horizon, so `u(T,·)` may have a kink or a jump.

For a function `C²` on the whole space, `feynman_kac_family` gives the expectation identity on any
filtration, for a state whose coefficients need not have continuous paths.  The theorems here ask
less of `u` and give the martingale.

The coefficients are processes, so they need not be functions of the state.  The law is the one
under which `B` is a Brownian family: for a price, a risk-neutral one, with `a` the risk-neutral
drift.  The function `u` is given; its existence is not proved here.

## Main results

* `exists_isLocalMartingale_discounted_of_pde`
* `exists_martingale_discounted_of_pde`
* `integral_discounted_eq_of_pde`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6
* [B. Øksendal, *Stochastic Differential Equations*][Oksendal2003], Theorem 8.2.1

## Tags

pricing equation, local martingale, Feynman–Kac formula, diffusion, MSC 91G20, MSC 60G44, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.FilteredIto.CommonIto

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.LocalIto
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ≥0} {ι J : Type*} [Fintype J] [Fintype ι] [DecidableEq ι]
  {B : J → ℝ≥0 → Ω → ℝ} {y : ι → Ω → ℝ} {a : ι → ℝ≥0 → Ω → ℝ} {b : ι → J → ℝ≥0 → Ω → ℝ}

omit [Fintype ι] [DecidableEq ι] in
/-- At time zero the state is its initial value. -/
private lemma localState_zero_ae [Countable ι] (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω)
    (hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j)) :
    ∀ᵐ ω ∂μ, (fun i ↦ localState hB y a hL i 0 ω) = fun i ↦ y i ω := by
  have h : ∀ᵐ ω ∂μ, ∀ i j, localItoMod (hB.filtered j) (hL i j) 0 ω = 0 :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦
      localItoMod_zero_ae (hB.filtered j) (hBc j) (hL i j)
  filter_upwards [h] with ω h
  funext i
  change y i ω + MathFinLib.AdaptedDrift.driftPath (a i) 0 ω + ∑ j, _ = y i ω
  rw [Finset.sum_eq_zero fun j _ ↦ h i j]
  simp [MathFinLib.AdaptedDrift.driftPath]

/-- **The discounted solution of the pricing equation is a local martingale.** The derivatives of
`u` and the equation are asked before a time `τ > S` only; the conclusion is frozen at `S`. -/
theorem exists_isLocalMartingale_discounted_of_pde (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    {τ : ℝ} {S : ℝ≥0} (hSτ : (S : ℝ) < τ) (hST : S ≤ T)
    (hu_t : ∀ p : ℝ × (ι → ℝ), p.1 < τ → HasLineDerivAt ℝ u (u_t p) p (1, 0))
    (hu_x : ∀ i, ∀ p : ℝ × (ι → ℝ), p.1 < τ →
      HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1))
    (hu_xx : ∀ i k, ∀ p : ℝ × (ι → ℝ), p.1 < τ →
      HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1))
    (huc : ContinuousOn u {p | p.1 < τ}) (hu_tc : ContinuousOn u_t {p | p.1 < τ})
    (hu_xc : ∀ i, ContinuousOn (u_x i) {p | p.1 < τ})
    (hu_xxc : ∀ i k, ContinuousOn (u_xx i k) {p | p.1 < τ}) (r : ℝ) :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioc 0 S, u_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, u_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, u_xx i k ((s : ℝ), fun k ↦ Y k s ω) * ∑ m, b i m s ω * b k m s ω
      - r * u ((s : ℝ), fun k ↦ Y k s ω) = 0) →
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      IsLocalMartingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = Real.exp (-r * (min t S : ℝ≥0)) * u (((min t S : ℝ≥0) : ℝ), fun i ↦ Y i (min t S) ω)
          - u (0, fun i ↦ y i ω) := by
  intro hL Y hpde
  -- change time so that the function is smooth everywhere and unchanged up to `S`
  obtain ⟨φ, φ', hφ, hφ'c, hφid, hφ'1, hφτ⟩ := MathFinLib.exists_hasDerivAt_time_clamp hSτ
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun t ↦ (hφ t).continuousAt
  let Φ (p : ℝ × (ι → ℝ)) : ℝ × (ι → ℝ) := (φ p.1, p.2)
  have hΦ : Continuous Φ := (hφc.comp continuous_fst).prodMk continuous_snd
  have hcomp {v : ℝ × (ι → ℝ) → ℝ} (hv : ContinuousOn v {p | p.1 < τ}) :
      Continuous fun p ↦ v (Φ p) := hv.comp_continuous hΦ fun p ↦ hφτ p.1
  let D (p : ℝ × (ι → ℝ)) : ℝ := Real.exp (-r * p.1)
  have hDc : Continuous D := Real.continuous_exp.comp (continuous_const.mul continuous_fst)
  have ht (p : ℝ × (ι → ℝ)) : HasLineDerivAt ℝ (fun p ↦ D p * u (Φ p))
      (D p * (φ' p.1 * u_t (Φ p) - r * u (Φ p))) p (1, 0) := by
    have hD : HasDerivAt (fun s : ℝ ↦ D (p + s • (1, 0))) (D p * -r) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).const_add p.1).const_mul (-r)).exp
      simpa [D] using h
    have hin : HasDerivAt (fun s : ℝ ↦ φ (p.1 + s) - φ p.1) (φ' p.1) 0 := by
      have h := hφ (p.1 + 0)
      rw [add_zero] at h
      exact (HasDerivAt.comp_const_add p.1 0 (by rwa [add_zero])).sub_const _
    have hout : HasDerivAt (fun s : ℝ ↦ u (Φ p + s • (1, 0))) (u_t (Φ p))
        (φ (p.1 + 0) - φ p.1) := by
      rw [add_zero, sub_self]
      exact hu_t (Φ p) (hφτ p.1)
    have hu : HasDerivAt (fun s : ℝ ↦ u (Φ (p + s • (1, 0)))) (u_t (Φ p) * φ' p.1) 0 := by
      refine (hout.comp (0 : ℝ) hin).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      simp [Φ, Prod.add_def]
    refine (hD.mul hu).congr_deriv ?_
    simp only [zero_smul, add_zero]
    ring
  have hspace {v v' : ℝ × (ι → ℝ) → ℝ} {i : ι}
      (hv : ∀ p : ℝ × (ι → ℝ), p.1 < τ → HasLineDerivAt ℝ v (v' p) p (0, Pi.single i 1))
      (p : ℝ × (ι → ℝ)) :
      HasLineDerivAt ℝ (fun p ↦ D p * v (Φ p)) (D p * v' (Φ p)) p (0, Pi.single i 1) := by
    have h := (hv (Φ p) (hφτ p.1)).const_mul (D p)
    simpa [HasLineDerivAt, D, Φ, Prod.add_def] using h
  obtain ⟨M, hMc, hMa, hM, hMeq⟩ := exists_isLocalMartingale_of_localState_time_drift_eq_zero
    (T := T) h0 hB hBc hy ha haCont hb hbCont (f := fun p ↦ D p * u (Φ p))
    (f_t := fun p ↦ D p * (φ' p.1 * u_t (Φ p) - r * u (Φ p)))
    (f_x := fun i p ↦ D p * u_x i (Φ p)) (f_xx := fun i k p ↦ D p * u_xx i k (Φ p))
    ht (fun i ↦ hspace (hu_x i)) (fun i k ↦ hspace (hu_xx i k)) (hDc.mul (hcomp huc))
    (hDc.mul (((hφ'c.comp continuous_fst).mul (hcomp hu_tc)).sub
      (continuous_const.mul (hcomp huc)))) (fun i ↦ hDc.mul (hcomp (hu_xc i)))
    (fun i k ↦ hDc.mul (hcomp (hu_xxc i k))) hST (by
      filter_upwards [hpde] with ω h s hs
      have hsS : (s : ℝ) ≤ S := NNReal.coe_le_coe.mpr hs.2
      refine Eq.trans ?_ ((congrArg (D ((s : ℝ), fun k ↦ Y k s ω) * ·) (h s hs)).trans
        (mul_zero _))
      simp only [Y, Φ, hφid _ hsS, hφ'1 _ hsS, one_mul, mul_assoc, ← Finset.mul_sum]
      ring)
  refine ⟨M, hMc, hMa, hM, ?_⟩
  filter_upwards [hMeq] with ω h t
  have htS : ((min t S : ℝ≥0) : ℝ) ≤ S := NNReal.coe_le_coe.mpr (min_le_right _ _)
  rw [h t]
  simp only [D, Φ, Y, hφid _ htS, hφid 0 S.coe_nonneg, mul_zero, Real.exp_zero, one_mul]

/-- **The discounted solution is a martingale up to the horizon.** The derivatives of `u` and the
equation are asked before `T` only. If `u` is bounded along the state before `T` and `u(t,Y_t)`
tends to `u(T,Y_T)` as `t` increases to `T`, the discounted value frozen at `T` has a version that
is a continuous martingale. -/
theorem exists_martingale_discounted_of_pde (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hu_t : ∀ p : ℝ × (ι → ℝ), p.1 < T → HasLineDerivAt ℝ u (u_t p) p (1, 0))
    (hu_x : ∀ i, ∀ p : ℝ × (ι → ℝ), p.1 < T →
      HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1))
    (hu_xx : ∀ i k, ∀ p : ℝ × (ι → ℝ), p.1 < T →
      HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1))
    (huc : ContinuousOn u {p | p.1 < (T : ℝ)}) (hu_tc : ContinuousOn u_t {p | p.1 < (T : ℝ)})
    (hu_xc : ∀ i, ContinuousOn (u_x i) {p | p.1 < (T : ℝ)})
    (hu_xxc : ∀ i k, ContinuousOn (u_xx i k) {p | p.1 < (T : ℝ)}) {r C : ℝ} :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo 0 T, u_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, u_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, u_xx i k ((s : ℝ), fun k ↦ Y k s ω) * ∑ m, b i m s ω * b k m s ω
      - r * u ((s : ℝ), fun k ↦ Y k s ω) = 0) →
    (∀ᵐ ω ∂μ, ∀ s < T, |u ((s : ℝ), fun k ↦ Y k s ω)| ≤ C) →
    (∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ u ((s : ℝ), fun k ↦ Y k s ω)) (𝓝[<] T)
      (𝓝 (u ((T : ℝ), fun k ↦ Y k T ω)))) →
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ StronglyAdapted ℱ M ∧
      Martingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, ∀ t, M t ω
        = Real.exp (-r * (min t T : ℝ≥0)) * u (((min t T : ℝ≥0) : ℝ), fun i ↦ Y i (min t T) ω)
          - u (0, fun i ↦ y i ω) := by
  intro hL Y hpde hbdd htend
  have hy0 : ∀ᵐ ω ∂μ, (fun i ↦ Y i 0 ω) = fun i ↦ y i ω := localState_zero_ae hB hBc hL
  let N (t : ℝ≥0) (ω : Ω) : ℝ :=
    Real.exp (-r * (min t T : ℝ≥0)) * u (((min t T : ℝ≥0) : ℝ), fun i ↦ Y i (min t T) ω)
      - u (0, fun i ↦ y i ω)
  rcases eq_zero_or_pos T with hT | hT
  · refine ⟨0, fun _ ↦ continuous_const, fun _ ↦ stronglyMeasurable_const,
      martingale_zero _ _ _, ?_⟩
    filter_upwards [hy0] with ω h t
    have h0t : min t T = 0 := by rw [hT]; exact min_zero t
    rw [h0t, h]
    simp
  obtain ⟨S, -, hS, hSlim⟩ := exists_seq_strictMono_tendsto' hT
  have hSτ (n : ℕ) : (S n : ℝ) < T := NNReal.coe_lt_coe.mpr (hS n).2
  have hloc (n : ℕ) := exists_isLocalMartingale_discounted_of_pde (T := T) h0 hB hBc hy ha haCont
    hb hbCont (hSτ n) (hS n).2.le hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc r
    (hpde.mono fun ω h s hs ↦ h s ⟨hs.1, hs.2.trans_lt (hS n).2⟩)
  choose M hMc hMa hM hMeq using hloc
  set K : ℝ := Real.exp (|r| * T) * C + C with hK
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ∀ t, ‖M n t ω‖ ≤ K := by
    filter_upwards [hMeq n, hbdd, hy0] with ω h hC h0' t
    have ht : min t (S n) < T := (min_le_right _ _).trans_lt (hS n).2
    have hu0 : |u (0, fun i ↦ y i ω)| ≤ C := by
      have := hC 0 hT
      rwa [h0'] at this
    rw [h t, Real.norm_eq_abs]
    refine (abs_sub _ _).trans (add_le_add ?_ hu0)
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hC _ ht) (abs_nonneg _) (Real.exp_pos _).le
    calc -r * (min t (S n) : ℝ≥0) ≤ |r| * (min t (S n) : ℝ≥0) :=
          mul_le_mul_of_nonneg_right (neg_le_abs r) (NNReal.coe_nonneg _)
      _ ≤ |r| * T := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht.le) (abs_nonneg r)
  have hMart (n : ℕ) : Martingale (M n) ℱ μ :=
    Locally.martingale_of_dominated (Locally.mono (fun _ h ↦ h.1) (hM n)) (hMa n) fun _ ↦
      ⟨fun _ ↦ K, integrable_const _, (hbound n).mono fun _ h s _ ↦ h s⟩
  have hMN : ∀ᵐ ω ∂μ, ∀ n, ∀ t ≤ S n, M n t ω = N t ω := by
    filter_upwards [ae_all_iff.mpr hMeq] with ω h n t ht
    simp only [h n t, N, min_eq_left ht, min_eq_left (ht.trans (hS n).2.le)]
    rfl
  have htendN : ∀ᵐ ω ∂μ, Tendsto (fun s ↦ N s ω) (𝓝[<] T) (𝓝 (N T ω)) := by
    filter_upwards [htend] with ω h
    have hexp : Tendsto (fun s : ℝ≥0 ↦ Real.exp (-r * s)) (𝓝[<] T) (𝓝 (Real.exp (-r * T))) :=
      ((by fun_prop : Continuous fun s : ℝ≥0 ↦ Real.exp (-r * s)).tendsto T).mono_left
        nhdsWithin_le_nhds
    simp only [N, min_self]
    refine ((hexp.mul h).sub_const _).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [min_eq_left (Set.mem_Iio.mp hs).le]
  have hlim : ∀ᵐ ω ∂μ, ∀ t, Tendsto (fun n ↦ M n t ω) atTop (𝓝 (N t ω)) := by
    filter_upwards [ae_all_iff.mpr hMeq, htendN] with ω h hN t
    rcases lt_or_ge t T with ht | ht
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hSlim.eventually_const_lt ht] with n hn
      simp only [h n t, N, min_eq_left hn.le, min_eq_left ht.le]
      rfl
    · have hNT : N t ω = N T ω := by simp only [N, min_eq_right ht, min_self]
      have hSN : Tendsto (fun n ↦ N (S n) ω) atTop (𝓝 (N T ω)) :=
        hN.comp (tendsto_nhdsWithin_iff.mpr ⟨hSlim, Eventually.of_forall fun n ↦ (hS n).2⟩)
      rw [hNT]
      refine hSN.congr fun n ↦ ?_
      have hn : S n ≤ t := (hS n).2.le.trans ht
      simp only [h n t, N, min_eq_right hn, min_eq_left (hS n).2.le]
      rfl
  let X (t : ℝ≥0) (ω : Ω) : ℝ := limUnder atTop fun n ↦ M n t ω
  have hXN : ∀ᵐ ω ∂μ, ∀ t, X t ω = N t ω := hlim.mono fun ω h t ↦ (h t).limUnder_eq
  have hXa : StronglyAdapted ℱ X := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact StronglyMeasurable.limUnder fun n ↦ hMa n t
  have hXc : ∀ᵐ ω ∂μ, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T) := by
    filter_upwards [hXN, hMN, htendN] with ω hX h hN t ht
    simp only [hX]
    rcases ht.2.lt_or_eq with ht' | rfl
    · obtain ⟨n, hn⟩ := (hSlim.eventually_const_lt ht').exists
      refine ((hMc n ω).continuousAt.congr ?_).continuousWithinAt
      filter_upwards [eventually_lt_nhds hn] with s hs using h n s hs.le
    · exact (continuousWithinAt_Iio_iff_Iic.mp hN).mono Set.Icc_subset_Iic_self
  obtain ⟨Z, hZa, hZc, hZ⟩ := exists_continuous_version (T := T) (μ := μ) h0 hXa hXc
  have hZN : ∀ᵐ ω ∂μ, ∀ t, Z (min t T) ω = N t ω := by
    filter_upwards [hZ, hXN] with ω h hX t
    rw [h _ (min_le_right _ _), hX]
    simp only [N, min_assoc, min_self]
  have hZa' : StronglyAdapted ℱ fun t ↦ Z (min t T) := fun t ↦
    (hZa (min t T)).mono (ℱ.mono (min_le_left t T))
  refine ⟨fun t ↦ Z (min t T), fun ω ↦ (hZc ω).comp (continuous_id.min continuous_const), hZa',
    ⟨hZa', fun s t hst ↦ ?_⟩, hZN⟩
  have hconv (t : ℝ≥0) : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M n t ω) atTop (𝓝 (Z (min t T) ω)) := by
    filter_upwards [hlim, hZN] with ω h hZ
    rw [hZ]
    exact h t
  have hint (t : ℝ≥0) : Integrable (Z (min t T)) μ := by
    refine Integrable.of_bound ((hZa' t).mono (ℱ.le t)).aestronglyMeasurable K ?_
    filter_upwards [hconv t, ae_all_iff.mpr hbound] with ω h hb'
    exact le_of_tendsto' h.norm fun n ↦ hb' n t
  have hset (t : ℝ≥0) (A : Set Ω) :
      Tendsto (fun n ↦ ∫ ω in A, M n t ω ∂μ) atTop (𝓝 (∫ ω in A, Z (min t T) ω ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ K)
      (fun n ↦ ((hMa n t).mono (ℱ.le t)).aestronglyMeasurable) (integrable_const _)
      (fun n ↦ ae_restrict_of_ae ((hbound n).mono fun _ h ↦ h t)) (ae_restrict_of_ae (hconv t))
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hint t)
    (fun _ _ _ ↦ (hint s).integrableOn) (fun A hA _ ↦ ?_) (hZa' s).aestronglyMeasurable).symm
  exact tendsto_nhds_unique (hset s A)
    ((hset t A).congr fun n ↦ ((hMart n).setIntegral_eq hst hA).symm)

/-- **The price as an expectation.** Under the hypotheses of
`exists_martingale_discounted_of_pde`, the discounted value at the horizon has the expectation of
the value at time zero. -/
theorem integral_discounted_eq_of_pde (h0 : nullsAlg mΩ μ ≤ ℱ 0)
    (hB : IsBrownianFamily B ℱ μ)
    (hBc : ∀ j ω, Continuous fun t ↦ B j t ω) (hy : ∀ i, Measurable[ℱ 0] (y i))
    (ha : ∀ i, StronglyAdapted ℱ (a i)) (haCont : ∀ i ω, Continuous fun t ↦ a i t ω)
    (hb : ∀ i j, StronglyAdapted ℱ (b i j)) (hbCont : ∀ i j ω, Continuous fun t ↦ b i j t ω)
    {u u_t : ℝ × (ι → ℝ) → ℝ} {u_x : ι → ℝ × (ι → ℝ) → ℝ} {u_xx : ι → ι → ℝ × (ι → ℝ) → ℝ}
    (hu_t : ∀ p : ℝ × (ι → ℝ), p.1 < T → HasLineDerivAt ℝ u (u_t p) p (1, 0))
    (hu_x : ∀ i, ∀ p : ℝ × (ι → ℝ), p.1 < T →
      HasLineDerivAt ℝ u (u_x i p) p (0, Pi.single i 1))
    (hu_xx : ∀ i k, ∀ p : ℝ × (ι → ℝ), p.1 < T →
      HasLineDerivAt ℝ (u_x i) (u_xx i k p) p (0, Pi.single k 1))
    (huc : ContinuousOn u {p | p.1 < (T : ℝ)}) (hu_tc : ContinuousOn u_t {p | p.1 < (T : ℝ)})
    (hu_xc : ∀ i, ContinuousOn (u_x i) {p | p.1 < (T : ℝ)})
    (hu_xxc : ∀ i k, ContinuousOn (u_xx i k) {p | p.1 < (T : ℝ)}) {r C : ℝ} :
    let hL : ∀ i j, PathwiseSquareIntegrable ℱ T (b i j) :=
      fun i j ↦ PathwiseSquareIntegrable.ofContinuous (hb i j) (hbCont i j)
    let Y := localState hB y a hL
    (∀ᵐ ω ∂μ, ∀ s ∈ Set.Ioo 0 T, u_t ((s : ℝ), fun k ↦ Y k s ω)
      + ∑ i, u_x i ((s : ℝ), fun k ↦ Y k s ω) * a i s ω
      + (1 / 2) * ∑ i, ∑ k, u_xx i k ((s : ℝ), fun k ↦ Y k s ω) * ∑ m, b i m s ω * b k m s ω
      - r * u ((s : ℝ), fun k ↦ Y k s ω) = 0) →
    (∀ᵐ ω ∂μ, ∀ s < T, |u ((s : ℝ), fun k ↦ Y k s ω)| ≤ C) →
    (∀ᵐ ω ∂μ, Tendsto (fun s : ℝ≥0 ↦ u ((s : ℝ), fun k ↦ Y k s ω)) (𝓝[<] T)
      (𝓝 (u ((T : ℝ), fun k ↦ Y k T ω)))) →
    ∫ ω, Real.exp (-r * T) * u ((T : ℝ), fun i ↦ Y i T ω) ∂μ
      = ∫ ω, u (0, fun i ↦ y i ω) ∂μ := by
  intro hL Y hpde hbdd htend
  have hy0 : ∀ᵐ ω ∂μ, (fun i ↦ Y i 0 ω) = fun i ↦ y i ω := localState_zero_ae hB hBc hL
  rcases eq_zero_or_pos T with hT | hT
  · refine integral_congr_ae (hy0.mono fun ω h ↦ ?_)
    simp only [hT, NNReal.coe_zero, mul_zero, Real.exp_zero, one_mul, h]
  obtain ⟨M, -, -, hM, hMeq⟩ := exists_martingale_discounted_of_pde (T := T) h0 hB hBc hy ha
    haCont hb hbCont hu_t hu_x hu_xx huc hu_tc hu_xc hu_xxc (r := r) (C := C) hpde hbdd htend
  have hmean : ∫ ω, M T ω ∂μ = 0 := by
    have h := hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ T) MeasurableSet.univ
    simp only [Measure.restrict_univ] at h
    rw [← h]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hMeq, hy0] with ω h h0'
    have hstart : (fun i ↦ localState hB y a hL i 0 ω) = fun i ↦ y i ω := h0'
    rw [h 0, show min (0 : ℝ≥0) T = 0 from min_eq_left zero_le, hstart]
    simp
  have hint : Integrable (fun ω ↦ u (0, fun i ↦ y i ω)) μ := by
    have hu0 : Continuous fun x : ι → ℝ ↦ u (0, x) :=
      huc.comp_continuous (continuous_const.prodMk continuous_id) fun _ ↦
        NNReal.coe_pos.mpr hT
    refine Integrable.of_bound (hu0.measurable.comp
      (Measurable.of_eval fun i ↦ (hy i).mono (ℱ.le 0) le_rfl)).aestronglyMeasurable C ?_
    filter_upwards [hbdd, hy0] with ω h h0'
    have := h 0 hT
    rwa [h0'] at this
  have hsplit : (fun ω ↦ Real.exp (-r * T) * u ((T : ℝ), fun i ↦ Y i T ω))
      =ᵐ[μ] fun ω ↦ M T ω + u (0, fun i ↦ y i ω) := by
    filter_upwards [hMeq] with ω h
    rw [h T, min_self, sub_add_cancel]
  rw [integral_congr_ae hsplit, integral_add (hM.integrable T) hint, hmean, zero_add]

end MathFinLib.FilteredIto.CommonIto
