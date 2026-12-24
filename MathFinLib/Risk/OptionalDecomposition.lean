/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho, axknxla
-/
module

public import MathFinLib.Pricing.ContinuousMarket
public import MathFinLib.Risk.DynamicSuperhedging

import MathFinLib.Probability.Analysis.CondExpAgree

/-!
# Optional decomposition on a finite trading horizon

In an arbitrage-free market with finitely many assets and dates, on any probability space, a
process that is a supermartingale under every equivalent martingale measure is financed by one
predictable strategy and one increasing process of cumulative consumption, the same for all the
measures. Conversely such a decomposition makes an integrable process a supermartingale under
each of them.

It is enough to find, for each period, a position whose gain dominates the increment of the
process. This is superhedging of the increment from zero capital in the market of that single
period, so by duality it can fail only if some law makes the prices of the period fair and gives
the increment a positive expectation. The density of that law may be taken bounded above and away
from zero. Dividing its conditional expectation at the end of the period by the one at the start
gives an equivalent martingale measure of the whole market, which charges the increment with the
same conditional law and contradicts the supermartingale property. What the position earns above
the increment is the consumption of the period.

The positions need not be bounded, the initial σ-algebra is arbitrary, and assets may be
redundant, in which case the positions are not unique. The equalities hold almost surely. On a
finite state space with full support they hold in every state and the positions are bounded.

## Main results

* `exists_optionalDecomposition_ae`: the decomposition on a general probability space.
* `forall_isEMM_supermartingale_iff_exists_optionalDecomposition`: an adapted process integrable
  under every equivalent martingale measure is a supermartingale under all of them if and only if
  it has such a decomposition.
* `forall_isEMM_supermartingale_iff_exists_optionalDecomposition_of_nonneg`: for an adapted process
  with nonnegative terminal value only the initial value has to be integrable.
* `exists_optionalDecomposition`: the decomposition in every state of a finite full-support state
  space, for prices in any real Hilbert space.

## References

* [H. Föllmer and A. Schied, *Stochastic Finance: An Introduction in Discrete Time*][FollmerSchied],
  §7.2, uniform Doob decomposition.

## Tags

optional decomposition, supermartingale, predictable trading, consumption, equivalent martingale
measure, MSC 91G20, MSC 60G42, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace

variable {Ω F : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {𝓕 : Filtration ℕ mΩ} {P Q : Measure Ω} {S : ℕ → Ω → F} {T : ℕ} {V : ℕ → Ω → ℝ}

section General

variable [CompleteSpace F]

/-- **Changing the law of one period.** Let `W` be a density, bounded above and away from zero,
under which the prices of period `t` alone are fair. Its conditional expectation given `𝓕 (t + 1)`
divided by the one given `𝓕 t` is then the density of an equivalent martingale measure of the whole
market. A process that is a supermartingale under all of these therefore loses value over the
period under `W` as well. -/
private theorem IsEMM.integral_density_mul_sub_nonpos (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q')
    {t : ℕ} (ht : t < T) {W : Ω → ℝ} {κ K : ℝ} (hWm : Measurable W) (hκ : 0 < κ)
    (hW : ∀ ω, W ω ∈ Set.Icc κ K)
    (hfair : ∀ ξ : Ω → F, StronglyMeasurable[𝓕 t] ξ → (∃ C, ∀ ω, ‖ξ ω‖ ≤ C) →
      ∫ ω, W ω * ⟪ξ ω, S (t + 1) ω - S t ω⟫_ℝ ∂Q = 0) :
    ∫ ω, W ω * (V (t + 1) ω - V t ω) ∂Q ≤ 0 := by
  have := hQ.isProb
  -- bounded gains of one period are integrable with mean zero
  have hinc {s : ℕ} (hs : s < T) {ξ : Ω → F} (hξ : StronglyMeasurable[𝓕 s] ξ) {C : ℝ}
      (hC : ∀ ω, ‖ξ ω‖ ≤ C) : Integrable (fun ω ↦ ⟪ξ ω, S (s + 1) ω - S s ω⟫_ℝ) Q ∧
        ∫ ω, ⟪ξ ω, S (s + 1) ω - S s ω⟫_ℝ ∂Q = 0 := by
    have h₁ := integrable_inner_sub (t := s + 1) hQ.martingale hξ (ae_of_all _ hC)
    have h₂ := integral_inner_sub_eq_zero hQ.martingale s.le_succ hξ (ae_of_all _ hC)
    simp only [min_eq_left hs.le, min_eq_left (Nat.succ_le_of_lt hs)] at h₁ h₂
    exact ⟨h₁, h₂⟩
  have hWi : Integrable W Q := .of_bound hWm.aestronglyMeasurable (max |κ| |K|)
    (ae_of_all _ fun ω ↦ abs_le_max_abs_abs (hW ω).1 (hW ω).2)
  -- versions of the conditional expectations of the density that stay in the interval
  have hL (n : ℕ) : ∃ L : Ω → ℝ, StronglyMeasurable[𝓕 n] L ∧ (∀ ω, L ω ∈ Set.Icc κ K) ∧
      ∀ k : Ω → ℝ, StronglyMeasurable[𝓕 n] k → Integrable k Q →
        ∫ ω, L ω * k ω ∂Q = ∫ ω, W ω * k ω ∂Q := by
    obtain ⟨ω₀⟩ : Nonempty Ω := Q.nonempty_of_neZero
    obtain ⟨L, hLm, hL, hLW⟩ := exists_condExp_mem (𝓕.le n) (convex_Icc κ K) isClosed_Icc
      ⟨_, hW ω₀⟩ hWi (ae_of_all _ hW)
    refine ⟨L, hLm, hL, fun k hk hki ↦ ?_⟩
    have hWk : Integrable (W * k) Q := hki.bdd_mul hWm.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ abs_le_max_abs_abs (hW ω).1 (hW ω).2)
    exact (integral_congr_ae ((condExp_mul_of_stronglyMeasurable_right hk hWk hWi).trans
      (hLW.mul .rfl))).symm.trans (integral_condExp (𝓕.le n))
  obtain ⟨L₁, hL₁m, hL₁, hL₁W⟩ := hL (t + 1)
  obtain ⟨L₀, hL₀m, hL₀, hL₀W⟩ := hL t
  have hL₀pos (ω : Ω) : 0 < L₀ ω := hκ.trans_le (hL₀ ω).1
  have hρm : StronglyMeasurable[𝓕 t] fun ω ↦ (L₀ ω)⁻¹ := hL₀m.measurable.inv.stronglyMeasurable
  have hρ0 (ω : Ω) : 0 < (L₀ ω)⁻¹ := inv_pos.2 (hL₀pos ω)
  have hρK (ω : Ω) : (L₀ ω)⁻¹ ≤ κ⁻¹ := inv_anti₀ hκ (hL₀ ω).1
  have hρn (ω : Ω) : ‖(L₀ ω)⁻¹‖ ≤ κ⁻¹ := by rw [Real.norm_of_nonneg (hρ0 ω).le]; exact hρK ω
  let U (ω : Ω) : ℝ := L₁ ω * (L₀ ω)⁻¹
  have hUm : StronglyMeasurable[𝓕 (t + 1)] U := hL₁m.mul (hρm.mono (𝓕.mono t.le_succ))
  have hU0 (ω : Ω) : 0 < U ω := mul_pos (hκ.trans_le (hL₁ ω).1) (hρ0 ω)
  have hUK (ω : Ω) : U ω ≤ K * κ⁻¹ := mul_le_mul (hL₁ ω).2 (hρK ω) (hρ0 ω).le
    (hκ.le.trans ((hL₁ ω).1.trans (hL₁ ω).2))
  have hUn (ω : Ω) : ‖U ω‖ ≤ K * κ⁻¹ := by rw [Real.norm_of_nonneg (hU0 ω).le]; exact hUK ω
  -- the new density leaves the information at `t` unchanged
  have hUk {k : Ω → ℝ} (hk : StronglyMeasurable[𝓕 t] k) (hki : Integrable k Q) :
      ∫ ω, U ω * k ω ∂Q = ∫ ω, k ω ∂Q := by
    have hρk : Integrable (fun ω ↦ (L₀ ω)⁻¹ * k ω) Q :=
      hki.bdd_mul (hρm.mono (𝓕.le t)).aestronglyMeasurable (ae_of_all _ hρn)
    calc ∫ ω, U ω * k ω ∂Q = ∫ ω, L₁ ω * ((L₀ ω)⁻¹ * k ω) ∂Q := by simp only [U, mul_assoc]
      _ = ∫ ω, L₀ ω * ((L₀ ω)⁻¹ * k ω) ∂Q :=
        (hL₁W _ ((hρm.mul hk).mono (𝓕.mono t.le_succ)) hρk).trans (hL₀W _ (hρm.mul hk) hρk).symm
      _ = ∫ ω, k ω ∂Q := by simp only [mul_inv_cancel_left₀ (hL₀pos _).ne']
  have hR := hQ.withDensity_ofReal (hUm.mono (𝓕.le (t + 1))).measurable hU0 hUK (by
    simpa using hUk stronglyMeasurable_const (integrable_const 1)) (by
    rintro _ ⟨φ, hφ, ⟨C, hC⟩, rfl⟩
    have hterm {s : ℕ} (hs : s < T) := hinc hs (hφ s hs) (hC (s + 1) hs)
    simp only [martingaleTransform, Finset.mul_sum]
    rw [integral_finsetSum _ fun s hs ↦ (hterm (Finset.mem_range.1 hs)).1.bdd_mul
      (hUm.mono (𝓕.le (t + 1))).aestronglyMeasurable (ae_of_all _ hUn)]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    have hsT := Finset.mem_range.1 hs
    rcases lt_trichotomy s t with hst | rfl | hst
    · -- earlier gains are known at `t`
      refine (hUk (((hφ s hsT).mono (𝓕.mono hst.le)).inner
        (((hQ.adapted hsT).mono (𝓕.mono hst)).sub ((hQ.adapted hsT.le).mono (𝓕.mono hst.le))))
        (hterm hsT).1).trans (hterm hsT).2
    · -- over the period itself the density `W` is fair
      have hξ : StronglyMeasurable[𝓕 s] fun ω ↦ (L₀ ω)⁻¹ • φ (s + 1) ω := hρm.smul (hφ s hsT)
      have hξC (ω : Ω) : ‖(L₀ ω)⁻¹ • φ (s + 1) ω‖ ≤ κ⁻¹ * C := by
        rw [norm_smul]
        exact mul_le_mul (hρn ω) (hC _ hsT ω) (norm_nonneg _) (inv_pos.2 hκ).le
      rw [← hfair _ hξ ⟨_, hξC⟩,
        ← hL₁W (fun ω ↦ ⟪(L₀ ω)⁻¹ • φ (s + 1) ω, S (s + 1) ω - S s ω⟫_ℝ)
          ((hξ.mono (𝓕.mono s.le_succ)).inner ((hQ.adapted hsT).sub
            ((hQ.adapted hsT.le).mono (𝓕.mono s.le_succ)))) (hinc hsT hξ hξC).1]
      simp only [U, real_inner_smul_left, mul_assoc]
    · -- later positions absorb the density
      have hξ : StronglyMeasurable[𝓕 s] fun ω ↦ U ω • φ (s + 1) ω :=
        (hUm.mono (𝓕.mono hst)).smul (hφ s hsT)
      have hξC (ω : Ω) : ‖U ω • φ (s + 1) ω‖ ≤ K * κ⁻¹ * C := by
        rw [norm_smul]
        exact mul_le_mul (hUn ω) (hC _ hsT ω) (norm_nonneg _) ((hU0 ω).le.trans (hUK ω))
      simpa only [real_inner_smul_left] using (hinc hsT hξ hξC).2)
  have := hR.isProb
  -- under the changed law the process loses value against the position `L₀`
  have hVR : ∫ ω, L₀ ω * (V (t + 1) ω - V t ω)
      ∂(Q.withDensity fun ω ↦ ENNReal.ofReal (U ω)) ≤ 0 := by
    have hVs := (hV _ hR).neg
    rw [← neg_nonneg, ← integral_neg]
    refine (integral_nonneg_of_ae ((hVs.condExp_sub_nonneg t.le_succ).mono fun ω hω ↦
      mul_nonneg (hL₀pos ω).le hω)).trans_eq ((integral_mul_condExp (𝓕.le t)
        ((hVs.integrable _).sub (hVs.integrable _)) hL₀m.measurable (C := K)
        fun ω ↦ (abs_of_pos (hL₀pos ω)).trans_le (hL₀ ω).2).trans
          (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)))
    simp only [Pi.sub_apply, Pi.neg_apply, min_eq_left ht.le,
      min_eq_left (Nat.succ_le_of_lt ht)]
    ring
  have hVi {n : ℕ} (hn : n ≤ T) : Integrable (V n) Q := by
    simpa only [min_eq_left hn] using (hV Q hQ).integrable n
  have hVm {n : ℕ} (hn : n ≤ T) : StronglyMeasurable[𝓕 n] (V n) := by
    simpa only [min_eq_left hn] using (hV Q hQ).stronglyAdapted n
  have hD : Integrable (fun ω ↦ V (t + 1) ω - V t ω) Q := (hVi ht).sub (hVi ht.le)
  have hL₀D : Integrable (fun ω ↦ L₀ ω * (V (t + 1) ω - V t ω)) Q := hD.bdd_mul (c := K)
    (hL₀m.mono (𝓕.le t)).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (hL₀pos ω).le]; exact (hL₀ ω).2)
  rw [(integrable_and_integral_withDensity_of_le (hUm.mono (𝓕.le (t + 1))).measurable
    (ae_of_all _ fun ω ↦ (hU0 ω).le) (ae_of_all _ hUK) hL₀D).2] at hVR
  rw [← hL₁W (fun ω ↦ V (t + 1) ω - V t ω) ((hVm ht).sub ((hVm ht.le).mono (𝓕.mono t.le_succ))) hD]
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω ↦ ?_)) hVR
  simp only [U, smul_eq_mul]
  rw [mul_assoc, inv_mul_cancel_left₀ (hL₀pos ω).ne']

omit [CompleteSpace F]

variable [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- Over each period, trading dominates the increment of a process that is a supermartingale under
every equivalent martingale measure. -/
private theorem IsEMM.exists_holding_dominates_increment (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q')
    {t : ℕ} (ht : t < T) :
    ∃ θ : Ω → F, StronglyMeasurable[𝓕 t] θ ∧
      ∀ᵐ ω ∂P, V (t + 1) ω - V t ω ≤ ⟪θ ω, S (t + 1) ω - S t ω⟫_ℝ := by
  have hmono : Monotone (t + · : ℕ → ℕ) := fun _ _ h ↦ Nat.add_le_add_left h t
  -- the market restricted to the period `(t, t + 1]`
  have hQ' : IsEMM (ContinuousMarket.sampledFiltration 𝓕 hmono) P (fun n ↦ S (t + n)) 1 Q :=
    .of_condExp_succ hQ.toIsEquivProbMeasure (fun n hn ↦ hQ.adapted (by omega))
      (fun n hn ↦ hQ.integrable (by omega)) fun n hn ↦ by
        obtain rfl : n = 0 := by omega
        exact (hQ.condExp_eq t.le_succ ht).symm
  have hgain (φ : ℕ → Ω → F) (ω : Ω) : martingaleTransform φ (fun n ↦ S (t + n)) 1 ω =
      ⟪φ 1 ω, S (t + 1) ω - S t ω⟫_ℝ := by simp [martingaleTransform]
  have hVi {n : ℕ} (hn : n ≤ T) : Integrable (V n) Q := by
    simpa only [min_eq_left hn] using (hV Q hQ).integrable n
  obtain ⟨φ, hφ, hle⟩ := hQ'.predictablySuperhedges_zero_of_forall_density
    (X := fun ω ↦ V (t + 1) ω - V t ω) ((hVi ht).sub (hVi ht.le)) fun W κ K hWm hκ hW hR ↦
      hQ.integral_density_mul_sub_nonpos hV ht hWm hκ hW fun ξ hξ ⟨C, hC⟩ ↦ by
        have hg : martingaleTransform (fun _ ↦ ξ) (fun n ↦ S (t + n)) 1 ∈
            tradedGains (ContinuousMarket.sampledFiltration 𝓕 hmono) (fun n ↦ S (t + n)) 1 :=
          martingaleTransform_mem_tradedGains (fun n hn ↦ by
            obtain rfl : n = 0 := by omega
            exact hξ) ⟨C, fun _ _ ↦ hC⟩
        have h := (hR.integrable_and_integral_gains hg).2
        rw [(integrable_and_integral_withDensity_of_le hWm
          (ae_of_all _ fun ω ↦ hκ.le.trans (hW ω).1) (ae_of_all _ fun ω ↦ (hW ω).2)
          (hQ'.integrable_and_integral_gains hg).1).2] at h
        simpa only [hgain, smul_eq_mul] using h
  refine ⟨φ 1, hφ 0 one_pos, hle.mono fun ω hω ↦ ?_⟩
  simpa only [hgain, Pi.zero_apply, zero_add] using hω

/-- **The optional decomposition theorem in discrete time.** In an arbitrage-free market with
finitely many assets and dates, let `V` be a supermartingale up to the horizon under every
equivalent martingale measure. Then `V` is its initial value plus the gains of predictable
positions minus an adapted increasing process started at zero. The same positions and the same
increasing process serve all the measures. The positions need not be bounded, and the initial
σ-algebra is arbitrary. -/
theorem exists_optionalDecomposition_ae [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hV : ∀ Q, IsEMM 𝓕 P S T Q → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q) :
    ∃ (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ),
      (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∀ n ≤ T, StronglyMeasurable[𝓕 n] (C n)) ∧ C 0 = 0 ∧ Monotone C ∧
      ∀ n ≤ T, V n =ᵐ[P] fun ω ↦ V 0 ω + martingaleTransform φ S n ω - C n ω := by
  obtain ⟨Q, hQ⟩ := (noArbitrage_iff_exists_isEMM hS).1 hNA
  have hVm {n : ℕ} (hn : n ≤ T) : StronglyMeasurable[𝓕 n] (V n) := by
    simpa only [min_eq_left hn] using (hV Q hQ).stronglyAdapted n
  choose! θ hθm hθ using fun t (ht : t < T) ↦ hQ.exists_holding_dominates_increment hV ht
  let φ (n : ℕ) : Ω → F := θ (n - 1)
  -- what trading earns over a period above the increment of `V` is consumed
  let e (k : ℕ) (ω : Ω) : ℝ := ⟪φ (k + 1) ω, S (k + 1) ω - S k ω⟫_ℝ - (V (k + 1) ω - V k ω)
  have he {k : ℕ} (hk : k < T) : StronglyMeasurable[𝓕 (k + 1)] (e k) :=
    (((hθm k hk).mono (𝓕.mono k.le_succ)).inner
      ((hS (k + 1) hk).sub ((hS k hk.le).mono (𝓕.mono k.le_succ)))).sub
      ((hVm hk).sub ((hVm hk.le).mono (𝓕.mono k.le_succ)))
  refine ⟨φ, fun n ω ↦ ∑ k ∈ Finset.range n, max (e k ω) 0, hθm, fun n hn ↦ ?_,
    funext fun ω ↦ by simp, fun m n hmn ω ↦ ?_, fun n hn ↦ ?_⟩
  · refine Finset.stronglyMeasurable_fun_sum (m := 𝓕 n) (Finset.range n) fun k hk ↦ ?_
    have hkn := Nat.succ_le_of_lt (Finset.mem_range.1 hk)
    exact (((he (hkn.trans hn)).mono (𝓕.mono hkn)).measurable.max
      measurable_const).stronglyMeasurable
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hmn)
      fun k _ _ ↦ le_max_right _ _
  · have hpos : ∀ᵐ ω ∂P, ∀ k < T, 0 ≤ e k ω :=
      ae_all_iff.2 fun k ↦ eventually_imp_distrib_left.2 fun hk ↦
        (hθ k hk).mono fun ω hω ↦ sub_nonneg.2 hω
    filter_upwards [hpos] with ω hω
    rw [Finset.sum_congr rfl fun k hk ↦
      max_eq_left (hω k ((Finset.mem_range.1 hk).trans_le hn))]
    simp only [e, Finset.sum_sub_distrib, Finset.sum_range_sub (fun k ↦ V k ω), martingaleTransform]
    ring

/-- **The optional decomposition as an equivalence.** An adapted process is a supermartingale up
to the horizon under every equivalent martingale measure if and only if it is integrable under
each of them and has an optional decomposition. -/
theorem forall_isEMM_supermartingale_iff_exists_optionalDecomposition [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hVm : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (V n)) :
    (∀ Q, IsEMM 𝓕 P S T Q → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q) ↔
      (∀ Q, IsEMM 𝓕 P S T Q → ∀ n ≤ T, Integrable (V n) Q) ∧
      ∃ (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ),
        (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
        (∀ n ≤ T, StronglyMeasurable[𝓕 n] (C n)) ∧ C 0 = 0 ∧ Monotone C ∧
        ∀ n ≤ T, V n =ᵐ[P] fun ω ↦ V 0 ω + martingaleTransform φ S n ω - C n ω := by
  refine ⟨fun hV ↦ ⟨fun Q hQ n hn ↦ ?_, exists_optionalDecomposition_ae hS hNA hV⟩, ?_⟩
  · simpa only [min_eq_left hn] using (hV Q hQ).integrable n
  rintro ⟨hVi, φ, C, hφ, -, -, hCmono, hdec⟩ Q hQ
  have := hQ.isProb
  refine supermartingale_nat (fun n ↦ (hVm _ (min_le_right n T)).mono (𝓕.mono (min_le_left n T)))
    (fun n ↦ hVi Q hQ _ (min_le_right n T)) fun n ↦ ?_
  rcases lt_or_ge n T with hn | hn
  · have hle := condExp_le_of_le_add_martingale_gain hQ.martingale (hVi Q hQ (n + 1) hn)
      (hVm n hn.le) (hφ n hn) (by
        filter_upwards [hQ.ac.ae_le (hdec n hn.le), hQ.ac.ae_le (hdec (n + 1) hn)] with ω h₁ h₂
        rw [min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn)]
        rw [martingaleTransform_succ, Pi.add_apply] at h₂
        have := hCmono n.le_succ ω
        dsimp only at h₁ h₂ this
        linarith)
    simpa only [min_eq_left hn.le, min_eq_left (Nat.succ_le_of_lt hn)] using hle
  · simp only [min_eq_right hn, min_eq_right (hn.trans n.le_succ)]
    exact (EventuallyEq.of_eq (condExp_of_stronglyMeasurable (𝓕.le n)
      ((hVm T le_rfl).mono (𝓕.mono hn)) (hVi Q hQ T le_rfl))).le

/-- **The optional decomposition of a process with nonnegative terminal value.** For such an adapted
process it is enough that the initial value be integrable under every equivalent martingale measure,
which holds automatically when the initial σ-algebra is trivial: the decomposition then makes the
process integrable at every date. -/
theorem forall_isEMM_supermartingale_iff_exists_optionalDecomposition_of_nonneg
    [IsProbabilityMeasure P]
    (hS : ∀ t ≤ T, StronglyMeasurable[𝓕 t] (S t)) (hNA : NoArbitrage 𝓕 P S T)
    (hVm : ∀ n ≤ T, StronglyMeasurable[𝓕 n] (V n)) (hVT : 0 ≤ᵐ[P] V T) :
    (∀ Q, IsEMM 𝓕 P S T Q → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q) ↔
      (∀ Q, IsEMM 𝓕 P S T Q → Integrable (V 0) Q) ∧
      ∃ (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ),
        (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
        (∀ n ≤ T, StronglyMeasurable[𝓕 n] (C n)) ∧ C 0 = 0 ∧ Monotone C ∧
        ∀ n ≤ T, V n =ᵐ[P] fun ω ↦ V 0 ω + martingaleTransform φ S n ω - C n ω := by
  rw [forall_isEMM_supermartingale_iff_exists_optionalDecomposition hS hNA hVm]
  refine and_congr_left fun ⟨φ, C, hφ, _, hC0, hCmono, hdec⟩ ↦
    ⟨fun h Q hQ ↦ h Q hQ 0 T.zero_le, fun h Q hQ n hn ↦ ?_⟩
  have hC (n : ℕ) (ω : Ω) : 0 ≤ C n ω := by simpa [hC0] using hCmono n.zero_le ω
  have hGT : ∀ᵐ ω ∂P, 0 ≤ V 0 ω + martingaleTransform φ S T ω - C T ω := by
    filter_upwards [hdec T le_rfl, hVT] with ω h₁ h₂
    exact h₁ ▸ h₂
  have hG {k : ℕ} (hk : k ≤ T) : Integrable (martingaleTransform φ S k) Q :=
    hQ.integrable_martingaleTransform_of_le hφ (h Q hQ).neg (hGT.mono fun ω hω ↦ by
      have := hC T ω
      simp only [Pi.neg_apply]
      linarith) hk
  -- the consumption up to `n` is at most the consumption up to the horizon
  refine integrable_of_le_of_le ((hVm n hn).mono (𝓕.le n)).aestronglyMeasurable
    ?_ ?_ ((hG hn).sub (hG le_rfl)) ((h Q hQ).add (hG hn))
  · filter_upwards [hQ.ac.ae_le (hdec n hn), hQ.ac.ae_le hGT] with ω h₁ h₂
    have := hCmono hn ω
    rw [h₁]
    simp only [Pi.sub_apply]
    linarith
  · filter_upwards [hQ.ac.ae_le (hdec n hn)] with ω h₁
    rw [h₁]
    exact sub_le_self _ (hC n ω)

end General

section FiniteStates

variable [CompleteSpace F] [Finite Ω]

/-- Under an equivalent martingale measure on a finite full-support state space, a process
that is a supermartingale under every equivalent martingale measure admits a predictable
trading strategy and an adapted increasing consumption process. The decomposition holds
in every state and at every date up to the horizon. It is
`forall_isEMM_supermartingale_iff_exists_optionalDecomposition` read in the finite-dimensional span
of the prices. -/
theorem exists_optionalDecomposition (hP : ∀ ω, 0 < P {ω}) (hQ : IsEMM 𝓕 P S T Q)
    (hV : ∀ Q', IsEMM 𝓕 P S T Q' → Supermartingale (fun n ↦ V (min n T)) 𝓕 Q') :
    ∃ (φ : ℕ → Ω → F) (C : ℕ → Ω → ℝ),
      (∀ n < T, StronglyMeasurable[𝓕 n] (φ (n + 1))) ∧
      (∃ K : ℝ, ∀ n ≤ T, ∀ ω, ‖φ n ω‖ ≤ K) ∧
      (∀ n ≤ T, StronglyMeasurable[𝓕 n] (C n)) ∧ C 0 = 0 ∧
      (∀ n < T, C n ≤ C (n + 1)) ∧
      ∀ n ≤ T, V n = fun ω ↦ V 0 ω + martingaleTransform φ S n ω - C n ω := by
  have := hQ.isProb
  obtain ⟨E, S', _, hS', hEMM⟩ := exists_finiteDimensional_prices S T
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hQ' : IsEMM 𝓕 Q S' T Q := ⟨⟨hQ.isProb, .rfl, .rfl⟩, ((hEMM 𝓕 P Q).2 hQ).martingale⟩
  obtain ⟨-, φ, C, hφ, hC, hC0, hCmono, hdec⟩ :=
    (forall_isEMM_supermartingale_iff_exists_optionalDecomposition (fun t ht ↦ hQ'.adapted ht)
      hQ'.noArbitrage fun n hn ↦ by
        simpa only [min_eq_left hn] using (hV Q hQ).stronglyAdapted n).1 fun R hR ↦
      hV R ((hEMM 𝓕 P R).1 ⟨hR.toIsEquivProbMeasure.comp hQ.toIsEquivProbMeasure, hR.martingale⟩)
  obtain ⟨K, hK⟩ := exists_bound_horizon T fun n ω ↦ ‖φ n ω‖
  refine ⟨fun n ω ↦ φ n ω, C, fun t ht ↦ continuous_subtype_val.comp_stronglyMeasurable (hφ t ht),
    ⟨K, fun n hn ω ↦ by simpa using hK n hn ω⟩, hC, hC0, fun n _ ↦ hCmono n.le_succ,
    fun n hn ↦ funext fun ω ↦ ?_⟩
  rw [(ae_iff_forall_of_singleton_ne_zero fun ω ↦ (hQ.pos_singleton hP ω).ne').1 (hdec n hn) ω]
  refine congrArg (V 0 ω + · - C n ω) (Finset.sum_congr rfl fun k hk ↦ ?_)
  have hk := (Finset.mem_range.1 hk).trans_le hn
  rw [← hS' k hk.le, ← hS' (k + 1) hk]
  rfl

end FiniteStates

end MathFinLib
