/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# The discounted value of a European put is a martingale up to maturity

A trader sells a put on a stock that follows `S_t = S₀ exp((r − σ²/2) t + σ B_t)`, `B` a Brownian
motion.  Its Black–Scholes value solves the pricing equation before maturity only: the payoff
`max (K − S) 0` has a kink at `S = K`, so the value has no derivative in the spot there at `T`.
`exists_martingale_discounted_of_pde` asks for no derivative at the horizon, and gives that the
discounted value `e^{−rt} P(S_t, T − t)`, less the premium `P(S₀, T)`, is a martingale that ends
at the discounted payoff less the premium.

## Main results

* `MathFinLib.Examples.DiscountedPutMartingale.martingale_discountedPut`

## References

* [I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*][KaratzasShreve1991],
  Theorem 5.7.6

## Tags

European put, pricing equation, martingale, Black–Scholes, MSC 91G20, JEL G13
-/

@[expose] public section

noncomputable section
namespace MathFinLib.Examples.DiscountedPutMartingale

open MeasureTheory ProbabilityTheory Filter Topology Set MathFinLib MathFinLib.FilteredIto
open MathFinLib.FilteredIto.CommonNoise MathFinLib.FilteredIto.CommonIto
  MathFinLib.FilteredIto.LocalIto MathFinLib.FilteredIto.CommonCovariation
open MathFinLib.ItoLocalMartingale (nullsAlg)
open scoped NNReal ENNReal Topology

/-- The put value at spot `S` with time `τ` to run, as a discounted expected payoff. At `τ = 0`
it is the payoff. -/
private def put (K r σ S τ : ℝ) : ℝ :=
  Real.exp (-(r * τ)) * ∫ z, max (K - bsTerminal S r σ τ z) 0 ∂gaussianReal 0 1

private lemma continuous_put (K r σ : ℝ) {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] {S τ : X → ℝ} (hS : Continuous S) (hτ : Continuous τ)
    (hS0 : ∀ x, 0 ≤ S x) : Continuous fun x ↦ put K r σ (S x) (τ x) := by
  refine (Real.continuous_exp.comp (continuous_const.mul hτ).neg).mul
    (continuous_of_dominated (bound := fun _ ↦ |K|) (fun x ↦ ?_) (fun x ↦ ae_of_all _ fun z ↦ ?_)
      (integrable_const _) (ae_of_all _ fun z ↦ ?_))
  · exact (by unfold bsTerminal; fun_prop : Continuous fun z ↦
      max (K - bsTerminal (S x) r σ (τ x) z) 0).aestronglyMeasurable
  · have h : 0 ≤ bsTerminal (S x) r σ (τ x) z := mul_nonneg (hS0 x) (Real.exp_pos _).le
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [le_abs_self K]) (abs_nonneg K)
  · unfold bsTerminal
    fun_prop

private lemma put_le {K r σ S τ T : ℝ} (hK : 0 < K) (hS : 0 ≤ S) (hτ : 0 ≤ τ) (hτT : τ ≤ T) :
    |put K r σ S τ| ≤ Real.exp (|r| * T) * K := by
  have h0 : 0 ≤ ∫ z, max (K - bsTerminal S r σ τ z) 0 ∂gaussianReal 0 1 :=
    integral_nonneg fun _ ↦ le_max_right _ _
  have h1 : ∫ z, max (K - bsTerminal S r σ τ z) 0 ∂gaussianReal 0 1 ≤ K := by
    refine (integral_mono (integrable_put_bsTerminal K S r σ τ) (integrable_const K)
      fun z ↦ max_le ?_ hK.le).trans_eq (by simp)
    have : 0 ≤ bsTerminal S r σ τ z := mul_nonneg hS (Real.exp_pos _).le
    linarith
  rw [put, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le h0)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) h1 h0 (Real.exp_pos _).le
  calc -(r * τ) ≤ |r| * τ := by
        rw [← neg_mul]; exact mul_le_mul_of_nonneg_right (neg_le_abs r) hτ
    _ ≤ |r| * T := mul_le_mul_of_nonneg_left hτT (abs_nonneg r)

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- **The discounted put value is a martingale up to maturity**, kink included: it has a
continuous martingale version that is `e^{−rt} P(S_t, T − t) − P(S₀, T)` before `T` and the
discounted payoff less the premium at `T`, with `P` the Black–Scholes put formula. -/
theorem martingale_discountedPut (h0 : nullsAlg mΩ μ ≤ ℱ 0) (hB : IsFilteredPreBrownian B ℱ μ)
    (hBc : ∀ ω, Continuous fun t ↦ B t ω) {K r σ S₀ : ℝ} (hK : 0 < K) (hσ : 0 < σ)
    (hS₀ : 0 < S₀) {T : ℝ≥0} (hT : 0 < T) :
    ∃ M : ℝ≥0 → Ω → ℝ, (∀ ω, Continuous fun t ↦ M t ω) ∧ Martingale M ℱ μ ∧
      ∀ᵐ ω ∂μ, (∀ t < T, M t ω = Real.exp (-(r * t))
          * bsPutFormula K r σ (S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω)) ((T : ℝ) - t)
          - bsPutFormula K r σ S₀ T) ∧
        M T ω = Real.exp (-(r * T))
          * max (K - S₀ * Real.exp ((r - σ ^ 2 / 2) * T + σ * B T ω)) 0
          - bsPutFormula K r σ S₀ T := by
  -- the state is `ν t + B t`, so that the spot is `S₀ exp (σ Y)`
  set ν : ℝ := (r - σ ^ 2 / 2) / σ with hν
  have h1 : PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    PathwiseSquareIntegrable.ofContinuous (fun _ ↦ stronglyMeasurable_const)
      (fun _ ↦ continuous_const)
  have hunit : ∀ᵐ ω ∂μ, ∀ t ≤ T, localItoMod hB h1 t ω = B t ω - B 0 ω := by
    refine ae_forall_eq_of_continuousOn T (localItoMod_continuousOn hB hBc h1)
      (ae_of_all _ fun ω ↦ ((hBc ω).sub continuous_const).continuousOn) fun t ht ↦ ?_
    filter_upwards [localItoMod_eq_continuousMod hB hBc h1 (oneKernel T) (coeFn_oneKernel T),
      FilteredIto.CommonContinuous.itoContinuousMod_modification hB T hB.measurable_eval hBc
        (oneKernel T) ht,
      itoProcessCLM_oneKernel hB T t ht] with ω h₁ h₂ h₃
    rw [h₁ t ht, h₂, h₃]
  have hB0 : ∀ᵐ ω ∂μ, B 0 ω = 0 := hB.toIsPreBrownianReal.eval_zero_ae_eq_zero
  have hG := IsBrownianFamily.singleton hB
  -- the value as a function of time and state, and its derivatives before `T`
  let S (p : ℝ × (Unit → ℝ)) : ℝ := S₀ * Real.exp (σ * p.2 ())
  let τ (p : ℝ × (Unit → ℝ)) : ℝ := max ((T : ℝ) - p.1) 0
  let u (p : ℝ × (Unit → ℝ)) : ℝ := put K r σ (S p) (τ p)
  let d₁ (p : ℝ × (Unit → ℝ)) : ℝ := bsd1 (S p) K r σ ((T : ℝ) - p.1)
  let d₂ (p : ℝ × (Unit → ℝ)) : ℝ := bsd2 (S p) K r σ ((T : ℝ) - p.1)
  let φ (p : ℝ × (Unit → ℝ)) : ℝ := gaussianPDFReal 0 1 (d₁ p)
  let u_t (p : ℝ × (Unit → ℝ)) : ℝ := -(σ * S p * φ p / (2 * Real.sqrt ((T : ℝ) - p.1))
    - r * K * Real.exp (-(r * ((T : ℝ) - p.1))) * Phi (-d₂ p))
  let u_x (p : ℝ × (Unit → ℝ)) : ℝ := σ * S p * (Phi (d₁ p) - 1)
  let u_xx (p : ℝ × (Unit → ℝ)) : ℝ :=
    σ ^ 2 * S p * (Phi (d₁ p) - 1) + σ * S p * φ p / Real.sqrt ((T : ℝ) - p.1)
  have hSpos (p) : 0 < S p := mul_pos hS₀ (Real.exp_pos _)
  have hput {p : ℝ × (Unit → ℝ)} {s : ℝ} (hs : 0 < s) :
      put K r σ (S p) s = bsPutFormula K r σ (S p) s :=
    (bsPutFormula_eq_exp_mul_integral (hSpos p) hK hσ hs).symm
  have huf {p : ℝ × (Unit → ℝ)} (hp : p.1 < T) :
      u p = bsPutFormula K r σ (S p) ((T : ℝ) - p.1) := by
    simp only [u, τ, max_eq_left (sub_pos.mpr hp).le, hput (sub_pos.mpr hp)]
  have hSc : Continuous S := by fun_prop
  have huc : Continuous u := continuous_put K r σ hSc
    ((continuous_const.sub continuous_fst).max continuous_const) fun p ↦ (hSpos p).le
  -- derivatives
  have hline (p : ℝ × (Unit → ℝ)) (s : ℝ) :
      (p + s • (((0 : ℝ), Pi.single () (1 : ℝ)) : ℝ × (Unit → ℝ))).1 = p.1 ∧
        S (p + s • (0, Pi.single () 1)) = S₀ * Real.exp (σ * (p.2 () + s)) := by
    simp [S]
  have hSx (p : ℝ × (Unit → ℝ)) :
      HasDerivAt (fun s ↦ S₀ * Real.exp (σ * (p.2 () + s))) (σ * S p) 0 := by
    have h := ((((hasDerivAt_id' (0 : ℝ)).const_add (p.2 ())).const_mul σ).exp).const_mul S₀
    refine h.congr_deriv ?_
    simp only [S, add_zero]
    ring
  have hS0 (p : ℝ × (Unit → ℝ)) : S₀ * Real.exp (σ * (p.2 () + 0)) = S p := by simp [S]
  have hut (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) : HasLineDerivAt ℝ u (u_t p) p (1, 0) := by
    have hτ : 0 < (T : ℝ) - p.1 := sub_pos.mpr hp
    have h := hasDerivAt_bsPutFormula_tau (r := r) hK hσ (hSpos p) hτ
    have h' : HasDerivAt (fun s ↦ bsPutFormula K r σ (S p) ((T : ℝ) - p.1 - s)) (u_t p) 0 :=
      HasDerivAt.comp_const_sub ((T : ℝ) - p.1) 0 (by rwa [sub_zero])
    refine h'.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hτ] with s hs
    have hps : (p + s • ((1 : ℝ), (0 : Unit → ℝ))).1 < T := by
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one]
      linarith
    rw [huf hps]
    simp [S, sub_add_eq_sub_sub]
  have hux (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) :
      HasLineDerivAt ℝ u (u_x p) p (0, Pi.single () 1) := by
    have hτ : 0 < (T : ℝ) - p.1 := sub_pos.mpr hp
    have h := (hasDerivAt_bsPutFormula_S (r := r) hK hσ (hSpos p) hτ).comp_of_eq 0 (hSx p)
      (hS0 p).symm
    have h' : HasDerivAt
        (fun s ↦ bsPutFormula K r σ (S₀ * Real.exp (σ * (p.2 () + s))) ((T : ℝ) - p.1))
        (u_x p) 0 := h.congr_deriv (by simp only [u_x, d₁]; ring)
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change u (p + s • (0, Pi.single () 1)) = _
    rw [huf (by rw [(hline p s).1]; exact hp), (hline p s).1, (hline p s).2]
  have huxx (p : ℝ × (Unit → ℝ)) (hp : p.1 < T) :
      HasLineDerivAt ℝ u_x (u_xx p) p (0, Pi.single () 1) := by
    have hτ : 0 < (T : ℝ) - p.1 := sub_pos.mpr hp
    have hd := (hasDerivAt_Phi_bsd1_S (r := r) hK hσ (hSpos p) hτ).comp_of_eq 0 (hSx p) (hS0 p).symm
    have h := ((hSx p).const_mul σ).mul (hd.sub_const 1)
    have h' : HasDerivAt (fun s ↦ σ * (S₀ * Real.exp (σ * (p.2 () + s)))
        * (Phi (bsd1 (S₀ * Real.exp (σ * (p.2 () + s))) K r σ ((T : ℝ) - p.1)) - 1))
        (u_xx p) 0 := by
      refine h.congr_deriv ?_
      have hsq : Real.sqrt ((T : ℝ) - p.1) ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have := (hSpos p).ne'
      have := hσ.ne'
      simp only [u_xx, φ, d₁, Function.comp_apply, hS0]
      field_simp
    refine h'.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
    change u_x (p + s • (0, Pi.single () 1)) = _
    simp only [u_x, d₁, (hline p s).1, (hline p s).2]
  -- continuity of the derivatives before `T`
  have hsqrt : ContinuousOn (fun p : ℝ × (Unit → ℝ) ↦ Real.sqrt ((T : ℝ) - p.1))
      {p | p.1 < (T : ℝ)} := by fun_prop
  have hsqrt0 : ∀ p ∈ {p : ℝ × (Unit → ℝ) | p.1 < (T : ℝ)}, Real.sqrt ((T : ℝ) - p.1) ≠ 0 :=
    fun p hp ↦ (Real.sqrt_pos.mpr (sub_pos.mpr hp)).ne'
  have hd₁c : ContinuousOn d₁ {p | p.1 < (T : ℝ)} := by
    refine ContinuousOn.div (ContinuousOn.add ?_ (by fun_prop))
      (continuousOn_const.mul hsqrt) fun p hp ↦ mul_ne_zero hσ.ne' (hsqrt0 p hp)
    exact (hSc.div_const K).continuousOn.log fun p _ ↦ (div_pos (hSpos p) hK).ne'
  have hd₂c : ContinuousOn d₂ {p | p.1 < (T : ℝ)} := hd₁c.sub (continuousOn_const.mul hsqrt)
  have hφc : ContinuousOn φ {p | p.1 < (T : ℝ)} := by
    have : Continuous (gaussianPDFReal 0 1) := by unfold gaussianPDFReal; fun_prop
    exact this.comp_continuousOn hd₁c
  have hΦ₁ : ContinuousOn (fun p ↦ Phi (d₁ p)) {p | p.1 < (T : ℝ)} :=
    continuous_Phi.comp_continuousOn hd₁c
  have hΦ₂ : ContinuousOn (fun p ↦ Phi (-d₂ p)) {p | p.1 < (T : ℝ)} :=
    continuous_Phi.comp_continuousOn hd₂c.neg
  have hSφ : ContinuousOn (fun p ↦ σ * S p * φ p) {p | p.1 < (T : ℝ)} :=
    (continuous_const.mul hSc).continuousOn.mul hφc
  have hu_tc : ContinuousOn u_t {p | p.1 < (T : ℝ)} :=
    ((hSφ.div (continuousOn_const.mul hsqrt) fun p hp ↦ mul_ne_zero two_ne_zero (hsqrt0 p hp)).sub
      ((by fun_prop : Continuous fun p : ℝ × (Unit → ℝ) ↦
        r * K * Real.exp (-(r * ((T : ℝ) - p.1)))).continuousOn.mul hΦ₂)).neg
  have hu_xc : ContinuousOn u_x {p | p.1 < (T : ℝ)} :=
    (continuous_const.mul hSc).continuousOn.mul (hΦ₁.sub continuousOn_const)
  have hu_xxc : ContinuousOn u_xx {p | p.1 < (T : ℝ)} :=
    ((continuous_const.mul hSc).continuousOn.mul (hΦ₁.sub continuousOn_const)).add
      (hSφ.div hsqrt hsqrt0)
  -- the state
  have hL : ∀ (_ : Unit) (_ : Unit), PathwiseSquareIntegrable ℱ T fun _ _ ↦ (1 : ℝ) :=
    fun _ _ ↦ h1
  have hY : ∀ᵐ ω ∂μ, ∀ t ≤ T, (fun i ↦ localState hG (fun _ _ ↦ 0) (fun _ _ _ ↦ ν)
      (b := fun _ _ _ _ ↦ (1 : ℝ)) hL i t ω) = fun _ ↦ ν * t + B t ω := by
    filter_upwards [hunit, hB0] with ω h h0' t ht
    funext i
    have hd : MathFinLib.AdaptedDrift.driftPath (fun _ (_ : Ω) ↦ ν) t ω = ν * t := by
      simp [MathFinLib.AdaptedDrift.driftPath, Measure.real,
        MathFinLib.ItoIntegralL2.timeMeasure_Ioc, mul_comm]
    simp only [localState, hd, Finset.univ_unique, Finset.sum_singleton, zero_add]
    rw [show localItoMod (hG.filtered default) (hL i default) t ω = B t ω - B 0 ω from h t ht,
      h0', sub_zero]
  have hspot (t : ℝ≥0) (ω : Ω) : S₀ * Real.exp (σ * (ν * t + B t ω))
      = S₀ * Real.exp ((r - σ ^ 2 / 2) * t + σ * B t ω) := by
    rw [hν]
    congr 2
    field_simp
  obtain ⟨M, hMc, -, hM, hMeq⟩ := exists_martingale_discounted_of_pde (T := T) (y := fun _ _ ↦ 0)
    (a := fun _ _ _ ↦ ν) (b := fun _ _ _ _ ↦ (1 : ℝ)) h0 hG (fun _ ↦ hBc)
    (fun _ ↦ measurable_const) (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ continuous_const)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ ↦ continuous_const) (u := u) (u_t := u_t)
    (u_x := fun _ ↦ u_x) (u_xx := fun _ _ ↦ u_xx) hut (fun _ ↦ hux) (fun _ _ ↦ huxx)
    huc.continuousOn hu_tc (fun _ ↦ hu_xc) (fun _ _ ↦ hu_xxc) (r := r)
    (C := Real.exp (|r| * T) * K) (by
      refine ae_of_all _ fun ω s hs ↦ ?_
      set p : ℝ × (Unit → ℝ) := ((s : ℝ), fun k ↦ localState hG (fun _ _ ↦ 0) (fun _ _ _ ↦ ν)
        (b := fun _ _ _ _ ↦ (1 : ℝ)) hL k s ω) with hp
      have hpT : p.1 < T := NNReal.coe_lt_coe.mpr hs.2
      have hτ : 0 < (T : ℝ) - p.1 := sub_pos.mpr hpT
      simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
      rw [huf hpT, bsPutFormula]
      simp only [u_t, u_x, u_xx]
      have hsq : Real.sqrt ((T : ℝ) - p.1) ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
      have hΦ := Phi_add_Phi_neg (d₁ p)
      have hνσ : ν * σ = r - σ ^ 2 / 2 := div_mul_cancel₀ _ hσ.ne'
      rw [show bsd1 (S p) K r σ ((T : ℝ) - p.1) = d₁ p from rfl,
        show bsd2 (S p) K r σ ((T : ℝ) - p.1) = d₂ p from rfl,
        show Phi (-d₁ p) = 1 - Phi (d₁ p) by linarith]
      linear_combination (S p * (Phi (d₁ p) - 1)) * hνσ)
    (by
      refine ae_of_all _ fun ω s hs ↦ ?_
      exact put_le hK (hSpos _).le (le_max_right _ _)
        (max_le (sub_le_self _ s.coe_nonneg) T.coe_nonneg))
    (by
      filter_upwards [hY] with ω h
      rw [h T le_rfl]
      have hc : Continuous fun s : ℝ≥0 ↦ u ((s : ℝ), fun _ ↦ ν * s + B s ω) :=
        huc.comp (NNReal.continuous_coe.prodMk (continuous_pi fun _ ↦
          (continuous_const.mul NNReal.continuous_coe).add (hBc ω)))
      refine ((hc.tendsto T).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [h s (le_of_lt hs)])
  refine ⟨M, hMc, hM, ?_⟩
  have h00 : u (0, fun _ ↦ 0) = bsPutFormula K r σ S₀ T := by
    have h : (0 : ℝ) < T := NNReal.coe_pos.mpr hT
    rw [huf (p := (0, fun _ ↦ 0)) h]
    simp [S]
  filter_upwards [hMeq, hY] with ω h hy
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · have htT : (t : ℝ) < T := NNReal.coe_lt_coe.mpr ht
    rw [h t, min_eq_left ht.le, hy t ht.le, h00, huf (p := ((t : ℝ), fun _ ↦ ν * t + B t ω)) htT,
      neg_mul]
    simp only [S, hspot]
  · rw [h T, min_self, hy T le_rfl, h00, neg_mul]
    simp only [u, τ, S, hspot, sub_self, max_self, put, bsTerminal, mul_zero,
      neg_zero, Real.exp_zero, one_mul, mul_one, Real.sqrt_zero, zero_mul, add_zero,
      integral_const, probReal_univ, one_smul]

end MathFinLib.Examples.DiscountedPutMartingale
