/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.BlockLaws
public import MathFinLib.Probability.Laws.CallTransform
import MathFinLib.Probability.Analysis.PrescribedMean

/-!
# SPX/VIX calibration: no potentials, and potentials where `h` is not integrable

For every law of the later index level there are smiles of the index and of the VIX at the first
date for which the theorem on integrable potentials applies. Two choices of weights and leaks for
the block laws of `Models/ModelFree/SpxVix/BlockLaws.lean` then show what can go wrong with the
Schrödinger potentials of the calibrated law of least entropy, although the three smiles have
densities.

**Crossing a level.** Fix a level `c`. For a martingale `(X, Y)` the mean distance by which the pair
crosses `c` is `E[(Y - c)⁺] - E[(X - c)⁺]`, a difference of two call prices (`integral_overshoot`).
So all calibrated laws cross a level by the same amount, and what one of them does not do, none of
them does. This is the reducibility of a martingale transport in the sense of Beiglböck and Juillet.
Nutz and Wiesel (Remark 2.2) use it for two marginals: without irreducibility there need not be an
equivalent coupling. The question here is whether the constraint on the VIX changes that.

**Example A.** Two copies of weight `1/2` and no leak. The block law does not cross the level `7/4`
between the two copies. So under no calibrated law can the index go from the lower copy to the upper
one, although the product of the marginals gives this event a positive probability. Then no
potentials exist. So the known obstruction stays in the presence of the VIX, for smiles whose
`S(X, V)` is in a compact subset of the body.

**Example B.** Weights `(3/4) (1/4) ^ n` and leaks `κ exp (-4 ^ max n k)` for `n ≠ k`, with a small
constant `κ > 0`. The block law crosses the level `(7/8) 2 ^ m` by at most `6 κ exp (-4 ^ m / 2)`.
By Markov's inequality a move from copy `0` to copy `m ≥ 1` has a probability of at most
`48 κ exp (-4 ^ m / 2)` under every calibrated law. All moves are possible, so potentials exist. But
on the high copies `|h|` has to be so large that `h` is not integrable.

In both examples, for `τ > 0`, the point `S(x, v)` lies in the interior of the convex hull of the
support of the law of `T(Y) = (Y, -(2/τ) log Y)` for all `x` and `v` in a copy of positive weight.
It is the barycentre of a law on the curve that the law of `Y` charges.

The smiles of both examples charge disjoint intervals. Whether the same happens for smiles that
charge one interval is not discussed here. By `SpxVix.IsCalibratingWeight.integrable_potentials`
neither of the two examples has calibrating weights.

If `X` and `V` are bounded and `S(X, V)` stays in the interior of the body, Theorem 3.1 of Liu
(2026) says for which smiles there are equivalent calibrated laws: a strict inequality has to hold
for every convex Lipschitz function that is not affine on the body. In Example A it fails for the
call `(x - 7/4)⁺`. By that theorem no calibrated law is equivalent to `μ ⊗ θ ⊗ ν`, and no
potentials have bounded parts. The example is not in the preprint, and that there are no measurable
potentials is proved here. Example B has an unbounded `X` and is outside that theorem. It is about
the option payoff `h(Y)`. The gain from `Δ` and the gain from `Γ` can fail to be integrable one by
one for another reason, if `V` approaches zero; this is Theorem 6.1 of Liu.

## Main definitions

* `SpxVix.weightA`: the weights of Example A.
* `SpxVix.weightB`, `SpxVix.leakB`: the weights and the leaks of Example B.

## Main results

* `SpxVix.exists_smiles_for_integrable_potentials`: for every law of `Y` there are smiles of `X` and
  `V`, with densities, that pass the test `SpxVix.IsCalibratingWeight`.
* `SpxVix.exists_isMinEntropy_without_potentials`: the law of least entropy can exist without
  potentials.
* `SpxVix.exists_potentials_not_integrable`: potentials can exist while `h` is never integrable.
* `SpxVix.integral_overshoot_of_mem`: all calibrated laws cross a level equally.
* `SpxVix.Block.meanPoint_mem_body`: `S(x, v)` lies in the body.

## References

* [Z. Liu, *Integrable potentials for joint SPX and VIX calibration*][Liu2026SpxVix],
  Theorems 3.1 and 6.1, preprint
* [M. Beiglböck and N. Juillet, *On a problem of optimal transport under marginal martingale
  constraints*][BeiglbockJuillet2016]
* [M. Nutz and J. Wiesel, *On the martingale Schrödinger bridge between two
  distributions*][NutzWiesel2024]

## Tags

SPX, VIX, joint calibration, martingale optimal transport, irreducible component, call price,
Schrödinger potentials, MSC 91G20, MSC 60E05, JEL G13
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal

namespace MathFinLib.SpxVix

/-! ### Crossing a level -/

section Crossing

variable {τ : ℝ} {μ θ ν : Measure ℝ} {Q : Measure ((ℝ × ℝ) × ℝ)}

theorem measurable_overshoot_X_Y (c : ℝ) : Measurable fun ω ↦ overshoot c (X ω) (Y ω) :=
  (measurable_overshoot c).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

/-- The overshoot at a level is integrable under every calibrated law. -/
theorem integrable_overshoot_of_mem [IsProbabilityMeasure ν] (hm : IsSmile μ θ ν)
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (c : ℝ) :
    Integrable (fun ω ↦ overshoot c (X ω) (Y ω)) Q := by
  have := hQ.1.isProbabilityMeasure
  exact integrable_overshoot (hQ.1.integrable_X hm.integrable_X)
    (hQ.1.integrable_Y hm.integrable_Y) c

/-- **All calibrated laws cross a level equally**: the mean overshoot at the level `c` is the
difference of the prices of the calls with strike `c` on `Y` and on `X`. -/
theorem integral_overshoot_of_mem [IsProbabilityMeasure ν] (hm : IsSmile μ θ ν)
    (hQ : Q ∈ calibratedLaws τ μ θ ν) (c : ℝ) :
    ∫ ω, overshoot c (X ω) (Y ω) ∂Q = callTransform ν c - callTransform μ c := by
  obtain ⟨hc, hY, -⟩ := hQ
  have := hc.isProbabilityMeasure
  have hle : info ≤ (inferInstance : MeasurableSpace ((ℝ × ℝ) × ℝ)) := measurable_fst.comap_le
  have hXi : Integrable X Q := hc.integrable_X hm.integrable_X
  have hYi : Integrable Y Q := hc.integrable_Y hm.integrable_Y
  have hA : MeasurableSet[info] {ω | c ≤ X ω} :=
    ⟨{z | c ≤ z.1}, measurableSet_le measurable_const measurable_fst, rfl⟩
  have h0 : ∫ ω in {ω | c ≤ X ω}, (Y ω - X ω) ∂Q = 0 := by
    rw [integral_sub hYi.integrableOn hXi.integrableOn, ← setIntegral_condExp hle hYi hA,
      setIntegral_congr_ae (hle _ hA) (hY.mono fun ω h _ ↦ h), sub_self]
  have h := integral_overshoot hXi hYi h0
  rwa [show Q.map Y = ν from hc.map_Y, show Q.map X = μ from hc.map_X] at h

end Crossing

/-! ### The affine map between the copies -/

section Rescale

/-- `rescale τ n` takes the points `S(2 ^ n x, v)` of copy `n` to the points `S(x, v)` of
copy `0`. -/
theorem rescale_meanPoint (τ : ℝ) (n : ℕ) {x : ℝ} (hx : 0 < x) (v : ℝ) :
    rescale τ n (meanPoint τ (2 ^ n * x, v)) = meanPoint τ (x, v) := by
  have h : (2 : ℝ) ^ n ≠ 0 := by positivity
  simp only [rescale, meanPoint, curve, Prod.mk_add_mk, Prod.mk.injEq, add_zero]
  refine ⟨by field_simp, ?_⟩
  rw [Real.log_mul h hx.ne', Real.log_pow]
  ring

/-- `rescale τ n` does not increase distances. -/
theorem dist_rescale_le (τ : ℝ) (n : ℕ) (z z' : ℝ × ℝ) :
    dist (rescale τ n z) (rescale τ n z') ≤ dist z z' := by
  rw [Prod.dist_eq, Prod.dist_eq]
  refine max_le_max ?_ ?_
  · rw [rescale, rescale, Real.dist_eq, Real.dist_eq, ← sub_div, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))
  · simp [rescale]

end Rescale

namespace Block

variable {τ : ℝ} (B : Block τ) {w : ℕ → ℝ} {ε : ℕ → ℕ → ℝ}

/-! ### The block law on rectangles -/

/-- `V` lies in the interval of the block. -/
theorem ae_mem_vLaw : ∀ᵐ v ∂B.vLaw, v ∈ Icc B.v₀ B.v₁ := ae_cond_mem measurableSet_Icc

/-- The uniform law of copy `n` is carried by `2 ^ n * [1, 3/2]`. -/
theorem ae_mem_landing (n : ℕ) : ∀ᵐ y ∂landing n, y ∈ Icc (2 ^ n : ℝ) (3 / 2 * 2 ^ n) := by
  filter_upwards [ae_mem_scaledUniform 1 (3 / 2) n] with y hy
  rwa [mul_one, mul_comm] at hy

/-- A start in copy `n` and a landing in copy `k`: where `X`, `V` and `Y` are. -/
theorem ae_mem_startLaw_prod (n k : ℕ) : ∀ᵐ ω ∂(B.startLaw n).prod (landing k),
    X ω ∈ Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁) ∧ V ω ∈ Icc B.v₀ B.v₁ ∧
      Y ω ∈ Icc (2 ^ k : ℝ) (3 / 2 * 2 ^ k) := by
  have h : (0 : ℝ) < 2 ^ n := by positivity
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (B.ae_mem_startLaw n),
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_mem_landing k)] with ω h₁ h₂
  exact ⟨⟨(le_div_iff₀' h).1 h₁.1.1, (div_le_iff₀' h).1 h₁.1.2⟩, h₁.2, h₂⟩

/-- What holds on every rectangle that the block law charges holds almost surely. -/
theorem ae_law (hε : ∀ n k, 0 ≤ ε n k) {P : (ℝ × ℝ) × ℝ → Prop}
    (h : ∀ n k, 0 < w n → n = k ∨ 0 < ε n k → ∀ ω, X ω ∈ Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁) →
      V ω ∈ Icc B.v₀ B.v₁ → Y ω ∈ Icc (2 ^ k : ℝ) (3 / 2 * 2 ^ k) → P ω) :
    ∀ᵐ ω ∂B.law w ε, P ω := by
  have hs {c : ℝ} {Q : Measure ((ℝ × ℝ) × ℝ)} (hc : 0 < c → ∀ᵐ ω ∂Q, P ω) :
      ∀ᵐ ω ∂ENNReal.ofReal c • Q, P ω := by
    rcases le_or_gt c 0 with h0 | h0
    · simp [ENNReal.ofReal_of_nonpos h0]
    · exact Measure.ae_smul_measure (hc h0) _
  have hp (n k : ℕ) (hw : 0 < w n) (hnk : n = k ∨ 0 < ε n k) :
      ∀ᵐ ω ∂(B.startLaw n).prod (landing k), P ω :=
    (B.ae_mem_startLaw_prod n k).mono fun ω hω ↦ h n k hw hnk ω hω.1 hω.2.1 hω.2.2
  rw [law_eq_sum]
  refine Measure.ae_sum_iff.2 fun n ↦ hs fun hw ↦
    (Measure.absolutelyContinuous_of_le (B.copyLaw_le (hε n))).ae_le ?_
  exact ae_add_measure_iff.2 ⟨hs fun _ ↦ hp n n hw (.inl rfl),
    Measure.ae_sum_iff.2 fun k ↦ hs fun hk ↦ hp n k hw (.inr hk)⟩

/-- What holds for `x` in every copy of positive weight holds almost surely for the law of `X`. -/
theorem ae_xLaw {P : ℝ → Prop}
    (h : ∀ n, 0 < w n → ∀ x ∈ Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁), P x) : ∀ᵐ x ∂B.xLaw w, P x := by
  refine Measure.ae_sum_iff.2 fun n ↦ ?_
  rcases le_or_gt (w n) 0 with h0 | h0
  · simp [ENNReal.ofReal_of_nonpos h0]
  · exact Measure.ae_smul_measure ((ae_mem_scaledUniform B.x₀ B.x₁ n).mono (h n h0)) _

/-! ### Weights without leaks -/

/-- Without leaks the mean inside a copy is `S(x, v)`. -/
theorem center_zero (τ : ℝ) (n : ℕ) (z : ℝ × ℝ) : center τ 0 n z = meanPoint τ z := by
  simp [center]

/-- The index levels of the block are positive. -/
theorem pos_of_mem {x : ℝ} (hx : x ∈ Icc B.x₀ B.x₁) : 0 < x := by
  linarith [B.one_le_x₀, hx.1]

/-- Without leaks the conditions of `IsLeak` concern the weights only. -/
theorem isLeak_zero {w : ℕ → ℝ} (h0 : ∀ n, 0 ≤ w n) (h1 : HasSum w 1)
    (h2 : Summable fun n ↦ w n * 2 ^ n) (h3 : Summable fun n ↦ w n * Real.log (w n)) :
    B.IsLeak w 0 where
  w_nonneg := h0
  hasSum_w := h1
  summable_mean := h2
  summable_entropy := h3
  ε_nonneg _ _ := le_rfl
  ε_le _ := h0
  tsum_ε_le n := by simp
  summable_ε n := by simp
  dist_center_le n x v hx _ := by
    rw [center_zero, rescale_meanPoint τ n (B.pos_of_mem hx), dist_self]
    exact B.r_pos.le

/-! ### The points `S(x, v)` lie in the body -/

/-- For `x` and `v` in a copy of positive weight, `S(x, v)` lies in the body: it is the barycentre
of a law on the curve that `Y` charges. -/
theorem meanPoint_mem_body (hτ : 0 < τ) (H : B.IsLeak w ε) [IsProbabilityMeasure (B.xLaw w)]
    [IsProbabilityMeasure B.vLaw] [IsProbabilityMeasure (B.yLaw w ε)]
    (hm : IsSmile (B.xLaw w) B.vLaw (B.yLaw w ε)) {n : ℕ} (hn : 0 < w n) {x v : ℝ}
    (hx : x ∈ Icc B.x₀ B.x₁) (hv : v ∈ Icc B.v₀ B.v₁) :
    meanPoint τ (2 ^ n * x, v) ∈ (problem τ hm).body := by
  set z := meanPoint τ (2 ^ n * x, v) with hz
  obtain ⟨_, -, hle⟩ := B.kernel_bounds n z
  have hac : B.kernel n z ≪ landing n := (Measure.absolutelyContinuous_of_le hle).trans
    Measure.smul_absolutelyContinuous
  obtain ⟨hi, hmean⟩ := B.integral_kernel n (z := z) hx hv (by
    rw [hz, rescale_meanPoint τ n (B.pos_of_mem hx), dist_self]; exact B.r_pos.le)
  have hnd (A : ℝ × ℝ →ᵃ[ℝ] ℝ) (hA : ∀ᵐ y ∂B.kernel n z, A (curve τ y) = 0) : A = 0 := by
    refine affine_eq_zero_of_strictConvexOn (u := fun y ↦ y) (strictConvexOn_neg_mul_log hτ)
      ?_ (fun a b h ↦ ?_) A hA
    · filter_upwards [hac.ae_le (ae_mem_landing n)] with y hy
      exact lt_of_lt_of_le (by positivity) hy.1
    · have h0 : ∀ᵐ y ∂B.kernel n z, y ∉ ({a, b} : Set ℝ) :=
        (hac.trans (scaledUniform_absolutelyContinuous _ _ n)).ae_le
          (measure_eq_zero_iff_ae_notMem.1 ((toFinite {a, b}).measure_zero volume))
      obtain ⟨y, h1, h2⟩ := (h.and h0).exists
      exact h2 h1
  have key := integral_mem_interior_convexHull_support hi hnd
  rw [hmean] at key
  refine interior_mono (convexHull_mono (Measure.AbsolutelyContinuous.support_mono
    (Measure.AbsolutelyContinuous.map ?_ (measurable_curve τ)))) key
  have h0 : ENNReal.ofReal (w n / 4) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  exact hac.trans ((Measure.absolutelyContinuous_smul h0).trans
    (Measure.absolutelyContinuous_of_le (B.smul_landing_le_yLaw H n)))

/-! ### How much the leaks move the mean -/

/-- By how much the leaks move the mean of `(Y, -(2/τ) log Y)` inside copy `n`: the differences
between `S(x, v)` and the means of the landing laws, weighted with the leaks, over the probability
to stay. -/
theorem center_sub_meanPoint {ε : ℕ → ℕ → ℝ} {n : ℕ} (h1 : Summable (ε n))
    (h2 : Summable fun k ↦ ε n k • ∫ y, curve τ y ∂landing k) (h3 : ∑' k, ε n k < 1)
    (z : ℝ × ℝ) : center τ ε n z - meanPoint τ z = (1 - ∑' k, ε n k)⁻¹ •
      ∑' k, ε n k • (meanPoint τ z - ∫ y, curve τ y ∂landing k) := by
  have h : 1 - ∑' k, ε n k ≠ 0 := by linarith
  simp_rw [smul_sub]
  rw [(h1.smul_const _).tsum_sub h2, h1.tsum_smul_const]
  refine smul_right_injective _ h ?_
  simp only [center]
  rw [smul_sub, smul_inv_smul₀ h, smul_inv_smul₀ h]
  module

end Block

/-! ### Weights and leaks of the examples -/

/-- The weights of Example A: two copies of weight `1/2`. -/
noncomputable def weightA (n : ℕ) : ℝ := if n < 2 then 1 / 2 else 0

/-- The weights of Example B. -/
noncomputable def weightB (n : ℕ) : ℝ := 3 / 4 * (1 / 4) ^ n

/-- The leaks of Example B. -/
noncomputable def leakB (κ : ℝ) (n k : ℕ) : ℝ :=
  if n = k then 0 else κ * Real.exp (-4 ^ max n k)

/-! ### Block laws without leaks -/

section NoLeaks

variable {τ : ℝ} (B : Block τ)

/-- Two copies of weight `1/2` without leaks are admissible. -/
theorem exampleA_isLeak : B.IsLeak weightA 0 := by
  have h (n : ℕ) (hn : n ∉ Finset.range 2) : weightA n = 0 := ite_eq_right (by simpa using hn)
  refine B.isLeak_zero (fun n ↦ by unfold weightA; split_ifs <;> norm_num) ?_ ?_ ?_
  · convert (hasSum_sum_of_ne_finset_zero h : HasSum weightA _) using 1
    norm_num [weightA, Finset.sum_range_succ]
  all_goals exact summable_of_ne_finset_zero (s := Finset.range 2) fun n hn ↦ by simp [h n hn]

end NoLeaks

/-! ### Example A -/

section ExampleA

variable {τ : ℝ} (B : Block τ)

private theorem eq_zero_or_one_of_weightA_pos {n : ℕ} (h : 0 < weightA n) : n = 0 ∨ n = 1 := by
  by_contra! hn
  rw [weightA, ite_eq_right (by omega)] at h
  exact h.false

/-- In Example A the index stays in `[1, 3]`. -/
theorem exampleA_ae_mem_Icc :
    (∀ᵐ x ∂B.xLaw weightA, x ∈ Icc (1 : ℝ) 3) ∧ ∀ᵐ y ∂B.yLaw weightA 0, y ∈ Icc (1 : ℝ) 3 := by
  have h₀ := B.one_le_x₀
  have h₁ := B.x₁_le
  constructor
  · refine B.ae_xLaw fun n hn x hx ↦ ?_
    rcases eq_zero_or_one_of_weightA_pos hn with rfl | rfl <;> constructor <;> linarith [hx.1, hx.2]
  · refine (ae_map_iff measurable_snd.aemeasurable measurableSet_Icc).2 (B.ae_law
      (fun _ _ ↦ le_rfl) fun n k hn hk ω _ _ hy ↦ ?_)
    obtain rfl : n = k := hk.resolve_right (lt_irrefl 0)
    change Y ω ∈ Icc (1 : ℝ) 3
    rcases eq_zero_or_one_of_weightA_pos hn with rfl | rfl <;> constructor <;> linarith [hy.1, hy.2]

/-- In Example A no calibrated law lets the index change the block. -/
theorem exampleA_null {Q : Measure ((ℝ × ℝ) × ℝ)}
    (hQ : Q ∈ calibratedLaws τ (B.xLaw weightA) B.vLaw (B.yLaw weightA 0)) :
    Q {ω | X ω < 7 / 4 ∧ 7 / 4 < Y ω} = 0 := by
  have H := exampleA_isLeak B
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  have hm := B.isSmile H
  have h₀ := B.one_le_x₀
  have h₁ := B.x₁_le
  -- the block law does not cross the level `7/4`
  have h0 : ∫ ω, overshoot (7 / 4) (X ω) (Y ω) ∂B.law weightA 0 = 0 := by
    refine integral_eq_zero_of_ae (B.ae_law (fun _ _ ↦ le_rfl) fun n k hn hk ω hx _ hy ↦ ?_)
    obtain rfl : n = k := hk.resolve_right (lt_irrefl 0)
    rcases eq_zero_or_one_of_weightA_pos hn with rfl | rfl
    · have : X ω < 7 / 4 := by linarith [hx.2]
      simp only [overshoot, this, ite_true, Pi.zero_apply]
      exact max_eq_right (by linarith [hy.2])
    · have : ¬X ω < 7 / 4 := by linarith [hx.1]
      simp only [overshoot, this, ite_false, Pi.zero_apply]
      exact max_eq_right (by linarith [hy.1])
  have h1 : ∫ ω, overshoot (7 / 4) (X ω) (Y ω) ∂Q = 0 :=
    ((integral_overshoot_of_mem hm hQ _).trans
      (integral_overshoot_of_mem hm (B.law_mem H) _).symm).trans h0
  rw [integral_eq_zero_iff_of_nonneg (fun ω ↦ overshoot_nonneg _ _ _)
    (integrable_overshoot_of_mem hm hQ _)] at h1
  refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.1 h1)
  have h2 : overshoot (7 / 4) (X ω) (Y ω) = Y ω - 7 / 4 := by
    rw [overshoot, ite_eq_left hω.1, max_eq_left (by linarith [hω.2])]
  simp only [mem_ofPred_eq, h2, Pi.zero_apply]
  linarith [hω.2]

/-- The product of the marginals does. -/
theorem exampleA_pos :
    (((B.xLaw weightA).prod B.vLaw).prod (B.yLaw weightA 0)) {ω | X ω < 7 / 4 ∧ 7 / 4 < Y ω}
      ≠ 0 := by
  have H := exampleA_isLeak B
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  have h₁ := B.x₁_le
  have hx := (B.le_measure_Icc H 0).2
  have hy := (B.le_measure_Icc H 1).1
  have hsub : (Icc (2 ^ 0 * B.x₀) (2 ^ 0 * B.x₁) ×ˢ univ) ×ˢ Icc (2 ^ 1 : ℝ) (3 / 2 * 2 ^ 1) ⊆
      {ω : (ℝ × ℝ) × ℝ | X ω < 7 / 4 ∧ 7 / 4 < Y ω} := by
    rintro ω ⟨⟨h, -⟩, h'⟩
    exact ⟨by change ω.1.1 < _; linarith [h.2], by change _ < ω.2; linarith [h'.1]⟩
  refine (lt_of_lt_of_le ?_ (measure_mono hsub)).ne'
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one]
  refine ENNReal.mul_pos (lt_of_lt_of_le ?_ hx).ne' (lt_of_lt_of_le ?_ hy).ne' <;>
  norm_num [weightA]

/-- In Example A the points `S(x, v)` fill a compact subset of the body. -/
theorem exampleA_interior (hτ : 0 < τ) [IsProbabilityMeasure (B.xLaw weightA)]
    [IsProbabilityMeasure B.vLaw]
    [IsProbabilityMeasure (B.yLaw weightA 0)]
    (hm : IsSmile (B.xLaw weightA) B.vLaw (B.yLaw weightA 0)) :
    ∃ N, IsCompact N ∧ N ⊆ (problem τ hm).body ∧
      ∀ᵐ x ∂B.xLaw weightA, ∀ᵐ v ∂B.vLaw, meanPoint τ (x, v) ∈ N := by
  have hc (n : ℕ) : ContinuousOn (fun z : ℝ × ℝ ↦ meanPoint τ (2 ^ n * z.1, z.2))
      (Icc B.x₀ B.x₁ ×ˢ Icc B.v₀ B.v₁) := by
    unfold meanPoint curve
    have (z : ℝ × ℝ) (hz : z ∈ Icc B.x₀ B.x₁ ×ˢ Icc B.v₀ B.v₁) : (2 : ℝ) ^ n * z.1 ≠ 0 :=
      (mul_pos (by positivity) (B.pos_of_mem hz.1)).ne'
    fun_prop (disch := assumption)
  refine ⟨⋃ n ∈ Finset.range 2, (fun z : ℝ × ℝ ↦ meanPoint τ (2 ^ n * z.1, z.2)) ''
    (Icc B.x₀ B.x₁ ×ˢ Icc B.v₀ B.v₁), (Finset.range 2).isCompact_biUnion fun n _ ↦
      (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (hc n), ?_, ?_⟩
  · refine iUnion₂_subset fun n hn ↦ ?_
    rintro _ ⟨z, hz, rfl⟩
    refine B.meanPoint_mem_body hτ (exampleA_isLeak B) hm ?_ hz.1 hz.2
    rw [weightA, ite_eq_left (by simpa using hn)]
    norm_num
  · refine B.ae_xLaw fun n hn x hx ↦ ?_
    filter_upwards [B.ae_mem_vLaw] with v hv
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    refine mem_iUnion₂.2 ⟨n, ?_, ⟨x / 2 ^ n, v⟩, ⟨?_, hv⟩, ?_⟩
    · have := eq_zero_or_one_of_weightA_pos hn
      simp only [Finset.mem_range]
      omega
    · exact ⟨(le_div_iff₀' h2).2 hx.1, (div_le_iff₀' h2).2 hx.2⟩
    · change meanPoint τ (2 ^ n * (x / 2 ^ n), v) = _
      rw [mul_div_cancel₀ _ h2.ne']

end ExampleA

/-! ### Example B -/

section ExampleB

variable {τ : ℝ} (B : Block τ)

theorem leakB_nonneg {κ : ℝ} (hκ : 0 ≤ κ) (n k : ℕ) : 0 ≤ leakB κ n k := by
  unfold leakB; split_ifs <;> positivity

/-- The leaks of Example B are at most geometric in the higher one of the two copies. -/
theorem leakB_le {κ : ℝ} (hκ : 0 ≤ κ) (n k : ℕ) : leakB κ n k ≤ κ * (1 / 4) ^ max n k := by
  unfold leakB
  split_ifs
  · positivity
  · gcongr
    have h := Real.add_one_le_exp ((4 : ℝ) ^ max n k)
    rw [Real.exp_neg, one_div, inv_pow]
    exact inv_anti₀ (by positivity) (by linarith)

/-- A leak times the largest index level that it involves. -/
theorem leakB_mul_le {κ : ℝ} (hκ : 0 ≤ κ) (n k : ℕ) :
    leakB κ n k * 2 ^ max n k ≤ κ * (1 / 2) ^ k := by
  calc leakB κ n k * 2 ^ max n k ≤ κ * (1 / 4) ^ max n k * 2 ^ max n k := by
        gcongr; exact leakB_le hκ n k
    _ = κ * (1 / 2) ^ max n k := by rw [mul_assoc, ← mul_pow]; norm_num
    _ ≤ κ * (1 / 2) ^ k := by
        gcongr κ * ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n k)

theorem leakB_le_geometric {κ : ℝ} (hκ : 0 ≤ κ) (n k : ℕ) : leakB κ n k ≤ κ * (1 / 2) ^ k :=
  (le_mul_of_one_le_right (leakB_nonneg hκ n k) (one_le_pow₀ (by norm_num))).trans
    (leakB_mul_le hκ n k)

theorem summable_leakB {κ : ℝ} (hκ : 0 ≤ κ) (n : ℕ) : Summable (leakB κ n) :=
  .of_nonneg_of_le (leakB_nonneg hκ n) (leakB_le_geometric hκ n)
    (summable_geometric_two.mul_left κ)

/-- For a small constant the leaks of Example B are admissible. -/
theorem exampleB_exists_isLeak : ∃ κ > 0, B.IsLeak weightB (leakB κ) := by
  set C := 3 * (1 + |2 / τ|) + B.v₁ ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hr := B.r_pos
  set κ := min (1 / 16) (B.r / (4 * C)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 / 16 := min_le_left _ _
  have hκ2 : 4 * κ * C ≤ B.r := by
    have := (le_div_iff₀ (by positivity)).1 (min_le_right (1 / 16) (B.r / (4 * C)))
    linarith
  have hsum (n : ℕ) : ∑' k, leakB κ n k ≤ 1 / 8 := by
    refine ((summable_leakB hκ0.le n).tsum_le_tsum (leakB_le_geometric hκ0.le n)
      (summable_geometric_two.mul_left κ)).trans ?_
    rw [tsum_mul_left, tsum_geometric_two]
    linarith
  have hgeo : HasSum (fun n : ℕ ↦ ((1 : ℝ) / 4) ^ n) (1 - 1 / 4)⁻¹ :=
    hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  refine ⟨κ, hκ0, ⟨fun n ↦ by unfold weightB; positivity, ?_, ?_, ?_, leakB_nonneg hκ0.le,
    fun n k ↦ ?_, hsum, fun n ↦ ?_, fun n x v hx hv ↦ ?_⟩⟩
  · have h := hgeo.mul_left (3 / 4)
    rwa [show (3 / 4 : ℝ) * (1 - 1 / 4)⁻¹ = 1 by norm_num] at h
  · refine (summable_geometric_two.mul_left (3 / 4)).congr fun n ↦ ?_
    rw [weightB, mul_assoc, ← mul_pow]
    norm_num
  · have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := (1 / 4 : ℝ)) (by norm_num)
    refine ((hgeo.summable.mul_left (3 / 4 * Real.log (3 / 4))).add
      (h.mul_left (3 / 4 * Real.log (1 / 4)))).congr fun n ↦ ?_
    rw [weightB, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    ring
  · refine (leakB_le hκ0.le n k).trans ?_
    have := pow_le_pow_of_le_one (a := (1 / 4 : ℝ)) (by norm_num) (by norm_num) (le_max_right n k)
    exact mul_le_mul (by linarith) this (by positivity) (by norm_num)
  · refine .of_nonneg_of_le (fun k ↦ mul_nonneg (leakB_nonneg hκ0.le n k) (by positivity))
      (fun k ↦ le_trans ?_ (leakB_mul_le hκ0.le n k)) (summable_geometric_two.mul_left κ)
    gcongr
    · exact leakB_nonneg hκ0.le n k
    · norm_num
    · exact le_max_right n k
  -- the mean moves by at most `4 κ C`
  · have hpow (j i : ℕ) (h : j ≤ i) : (2 : ℝ) ^ j ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
    have hx1 : (1 : ℝ) ≤ 2 ^ n * x :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (B.one_le_x₀.trans hx.1)
    have hS : ‖meanPoint τ (2 ^ n * x, v)‖ ≤ (1 + |2 / τ|) * (3 / 2 * 2 ^ n) + B.v₁ ^ 2 := by
      refine (norm_add_le _ _).trans (add_le_add ((norm_curve_le τ hx1).trans ?_) ?_)
      · have := mul_le_mul_of_nonneg_right (hx.2.trans B.x₁_le) (by positivity : (0 : ℝ) ≤ 2 ^ n)
        exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      · have : 0 ≤ v := B.v₀_pos.le.trans hv.1
        rw [Prod.norm_def]
        simpa [sq_nonneg] using pow_le_pow_left₀ this hv.2 2
    have hterm (k : ℕ) : ‖leakB κ n k • (meanPoint τ (2 ^ n * x, v) -
        ∫ y, curve τ y ∂Block.landing k)‖ ≤ C * κ * (1 / 2) ^ k := by
      have h1 : ‖meanPoint τ (2 ^ n * x, v) - ∫ y, curve τ y ∂Block.landing k‖ ≤
          C * 2 ^ max n k := by
        refine (norm_sub_le _ _).trans
          ((add_le_add hS (Block.integrable_curve_landing τ k).2).trans ?_)
        have h2 := hpow n _ (le_max_left n k)
        have h3 := hpow k _ (le_max_right n k)
        have h4 : (1 : ℝ) ≤ 2 ^ max n k := one_le_pow₀ (by norm_num)
        have h5 : 0 ≤ 1 + |2 / τ| := by positivity
        have h6 := mul_le_mul_of_nonneg_left h2 h5
        have h7 := mul_le_mul_of_nonneg_left h3 h5
        have h8 := mul_le_mul_of_nonneg_left h4 (sq_nonneg B.v₁)
        rw [hC]
        linarith
      rw [norm_smul, Real.norm_of_nonneg (leakB_nonneg hκ0.le n k)]
      calc _ ≤ leakB κ n k * (C * 2 ^ max n k) :=
            mul_le_mul_of_nonneg_left h1 (leakB_nonneg hκ0.le n k)
        _ = C * (leakB κ n k * 2 ^ max n k) := by ring
        _ ≤ C * (κ * (1 / 2) ^ k) :=
            mul_le_mul_of_nonneg_left (leakB_mul_le hκ0.le n k) hC0.le
        _ = _ := by ring
    have hland : Summable fun k ↦ leakB κ n k • ∫ y, curve τ y ∂Block.landing k := by
      refine .of_norm_bounded (g := fun k ↦ (1 + |2 / τ|) * (3 / 2) * (κ * (1 / 2) ^ k))
        ((summable_geometric_two.mul_left κ).mul_left _) fun k ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (leakB_nonneg hκ0.le n k)]
      calc _ ≤ leakB κ n k * ((1 + |2 / τ|) * (3 / 2) * 2 ^ max n k) :=
            mul_le_mul_of_nonneg_left ((Block.integrable_curve_landing τ k).2.trans
              (mul_le_mul_of_nonneg_left (hpow k _ (le_max_right n k)) (by positivity)))
              (leakB_nonneg hκ0.le n k)
        _ = (1 + |2 / τ|) * (3 / 2) * (leakB κ n k * 2 ^ max n k) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (leakB_mul_le hκ0.le n k) (by positivity)
    rw [← rescale_meanPoint τ n (B.pos_of_mem hx)]
    refine (dist_rescale_le τ n _ _).trans (le_trans ?_ hκ2)
    rw [dist_eq_norm, Block.center_sub_meanPoint (summable_leakB hκ0.le n) hland
      (by linarith [hsum n]), norm_smul]
    have h1 : ‖∑' k, leakB κ n k • (meanPoint τ (2 ^ n * x, v) -
        ∫ y, curve τ y ∂Block.landing k)‖ ≤ C * κ * 2 :=
      tsum_of_norm_bounded (hasSum_geometric_two.mul_left (C * κ)) hterm
    have h2 : ‖(1 - ∑' k, leakB κ n k)⁻¹‖ ≤ 2 := by
      have := hsum n
      rw [Real.norm_of_nonneg (inv_nonneg.2 (by linarith)), inv_le_comm₀ (by linarith) two_pos]
      linarith
    calc _ ≤ 2 * (C * κ * 2) := mul_le_mul h2 h1 (norm_nonneg _) two_pos.le
      _ = 4 * κ * C := by ring

/-- On the rectangle of a start in copy `n` and a landing in copy `k` the level `(7/8) 2 ^ m` is
crossed only if `n ≠ k` and one of the copies is copy `m` or a higher one. -/
theorem Block.overshoot_startLaw_prod (n k m : ℕ) : ∀ᵐ ω ∂(B.startLaw n).prod (Block.landing k),
    ((n = k ∨ max n k < m) → overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω) = 0) ∧
      (m ≤ max n k → overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω) ≤ 3 / 2 * 2 ^ max n k) := by
  filter_upwards [B.ae_mem_startLaw_prod n k] with ω hω
  obtain ⟨hx, -, hy⟩ := hω
  have h2 (j : ℕ) : (0 : ℝ) < 2 ^ j := by positivity
  have hpow (j i : ℕ) (h : j ≤ i) : (2 : ℝ) ^ j ≤ 2 ^ i := pow_le_pow_right₀ (by norm_num) h
  have hx1 : 2 ^ n ≤ X ω := (le_mul_of_one_le_right (h2 n).le B.one_le_x₀).trans hx.1
  have hx2 : X ω ≤ 3 / 2 * 2 ^ n := by
    have := mul_le_mul_of_nonneg_left B.x₁_le (h2 n).le
    linarith [hx.2]
  have hlow (h : max n k < m) : overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω) = 0 := by
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h3 := hpow n j (by omega)
    have h4 := hpow k j (by omega)
    have h5 := h2 j
    rw [overshoot, pow_succ, ite_eq_left (by linarith), max_eq_right (by linarith [hy.2])]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro (rfl | h)
    · rcases lt_or_ge n m with h | h
      · exact hlow (by simpa using h)
      · have h3 := hpow m n h
        have h4 := h2 m
        rw [overshoot, ite_eq_right (by linarith), max_eq_right (by linarith [hy.1])]
    · exact hlow h
  · have h3 := hpow m _ h
    have h4 := hpow k _ (le_max_right n k)
    have h5 := h2 m
    unfold overshoot
    split_ifs <;> exact max_le (by linarith [hy.1, hy.2]) (by positivity)

/-- The share of the move from copy `n` to copy `k` in the crossing of the level `(7/8) 2 ^ m`. -/
theorem leakB_mul_lintegral_le {κ : ℝ} (hκ : 0 ≤ κ) (n k m : ℕ) :
    ENNReal.ofReal (leakB κ n k) *
        ∫⁻ ω, ENNReal.ofReal (overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω))
          ∂(B.startLaw n).prod (Block.landing k) ≤
      ENNReal.ofReal (3 * κ * Real.exp (-(4 ^ m / 2)) * (1 / 2) ^ k) := by
  rcases eq_or_ne n k with rfl | hnk
  · simp [leakB]
  rcases lt_or_ge (max n k) m with h | h
  · rw [lintegral_congr_ae (g := 0)
      ((B.overshoot_startLaw_prod n k m).mono fun ω hω ↦ by simp [hω.1 (.inr h)])]
    simp
  have h1 : ∫⁻ ω, ENNReal.ofReal (overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω))
      ∂(B.startLaw n).prod (Block.landing k) ≤ ENNReal.ofReal (3 / 2 * 2 ^ max n k) := by
    refine (lintegral_mono_ae ((B.overshoot_startLaw_prod n k m).mono fun ω hω ↦
      ENNReal.ofReal_le_ofReal (hω.2 h))).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  refine (mul_le_mul_right h1 _).trans ?_
  rw [← ENNReal.ofReal_mul (leakB_nonneg hκ n k)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h4 : (4 : ℝ) ^ m ≤ 4 ^ max n k := pow_le_pow_right₀ (by norm_num) h
  -- `exp (-x)` is the square of `exp (-x / 2)`, and one factor is at most `2 / x`
  have h2 : Real.exp (-4 ^ max n k) ≤ Real.exp (-(4 ^ m / 2)) * (2 / 4 ^ max n k) := by
    have h0 : (0 : ℝ) < 4 ^ max n k := by positivity
    have h1 : Real.exp (-((4 : ℝ) ^ max n k / 2)) ≤ 2 / 4 ^ max n k := by
      rw [Real.exp_neg, ← inv_div _ (2 : ℝ)]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((4 : ℝ) ^ max n k / 2)])
    calc Real.exp (-4 ^ max n k)
        = Real.exp (-(4 ^ max n k / 2)) * Real.exp (-(4 ^ max n k / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  have h3 : (1 / 2 : ℝ) ^ max n k ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_right n k)
  have h5 : (2 : ℝ) / 4 ^ max n k * 2 ^ max n k = 2 * (1 / 2) ^ max n k := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_div, inv_pow]
    field_simp
  rw [leakB, ite_eq_right hnk]
  calc κ * Real.exp (-4 ^ max n k) * (3 / 2 * 2 ^ max n k)
      ≤ κ * (Real.exp (-(4 ^ m / 2)) * (2 / 4 ^ max n k)) * (3 / 2 * 2 ^ max n k) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hκ) (by positivity)
    _ = 3 / 2 * κ * Real.exp (-(4 ^ m / 2)) * (2 / 4 ^ max n k * 2 ^ max n k) := by ring
    _ = 3 * κ * Real.exp (-(4 ^ m / 2)) * (1 / 2) ^ max n k := by rw [h5]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- The block law of Example B crosses the level `(7/8) 2 ^ m` by at most `6 κ exp (-4 ^ m / 2)`. -/
theorem integral_overshoot_law_B_le {κ : ℝ} (hκ : 0 ≤ κ) (H : B.IsLeak weightB (leakB κ)) (m : ℕ) :
    ∫ ω, overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω) ∂B.law weightB (leakB κ) ≤
      6 * κ * Real.exp (-(4 ^ m / 2)) := by
  set c : ℝ := 7 / 8 * 2 ^ m
  set E := Real.exp (-((4 : ℝ) ^ m / 2)) with hE
  have h0 (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (overshoot c (X ω) (Y ω)) ∂(B.startLaw n).prod (Block.landing n) =
        0 := by
    rw [lintegral_congr_ae (g := 0)
      ((B.overshoot_startLaw_prod n n m).mono fun ω hω ↦ by simp [c, hω.1 (.inl rfl)])]
    simp
  have h1 (n : ℕ) : ∑' k, ENNReal.ofReal (leakB κ n k) *
      ∫⁻ ω, ENNReal.ofReal (overshoot c (X ω) (Y ω)) ∂(B.startLaw n).prod (Block.landing k) ≤
        ENNReal.ofReal (6 * κ * E) := by
    refine (tsum_le_tsum (leakB_mul_lintegral_le B hκ n · m)).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity)
      (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
    congr 1
    ring
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ overshoot_nonneg c _ _)
    (measurable_overshoot_X_Y c).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [Block.law_eq_sum, lintegral_sum_measure]
  calc _ ≤ ∑' n, ENNReal.ofReal (weightB n) * ENNReal.ofReal (6 * κ * E) := by
        refine tsum_le_tsum fun n ↦ ?_
        rw [lintegral_smul_measure, smul_eq_mul]
        refine mul_le_mul_right ((lintegral_mono' (B.copyLaw_le (H.ε_nonneg n)) le_rfl).trans ?_) _
        simp only [lintegral_smul_measure, lintegral_add_measure, lintegral_sum_measure, h0,
          smul_eq_mul, mul_zero, zero_add]
        exact h1 n
    _ = _ := by rw [ENNReal.tsum_mul_right, H.tsum_ofReal_weight, one_mul]

/-- **Rare moves**: under every calibrated law of Example B, a move from copy `0` to copy `m`
has a probability of at most the order `exp (-4 ^ m / 2)`. -/
theorem exampleB_rare {κ : ℝ} (hκ : 0 ≤ κ) (H : B.IsLeak weightB (leakB κ)) :
    ∃ K, ∀ m : ℕ, 1 ≤ m →
      ∀ Q ∈ calibratedLaws τ (B.xLaw weightB) B.vLaw (B.yLaw weightB (leakB κ)),
        Q {ω | X ω < 7 / 4 ∧ Y ω ∈ Icc (2 ^ m : ℝ) (3 / 2 * 2 ^ m)} ≤
          ENNReal.ofReal (K * Real.exp (-(4 ^ m / 2))) := by
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  have hm := B.isSmile H
  refine ⟨48 * κ, fun m hm1 Q hQ ↦ ?_⟩
  have := hQ.1.isProbabilityMeasure
  have hi := integrable_overshoot_of_mem hm hQ (7 / 8 * 2 ^ m)
  have h2 : (2 : ℝ) ≤ 2 ^ m := le_self_pow₀ (by norm_num) (by omega)
  -- Markov's inequality for the crossing of the level `(7/8) 2 ^ m`
  have h3 := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ overshoot_nonneg _ _ _)
    hi (1 / 8)
  have h4 : ∫ ω, overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω) ∂Q ≤ 6 * κ * Real.exp (-(4 ^ m / 2)) :=
    ((integral_overshoot_of_mem hm hQ _).trans
      (integral_overshoot_of_mem hm (B.law_mem H) _).symm).trans_le
        (integral_overshoot_law_B_le B hκ H m)
  have hsub : {ω | X ω < 7 / 4 ∧ Y ω ∈ Icc (2 ^ m : ℝ) (3 / 2 * 2 ^ m)} ⊆
      {ω | 1 / 8 ≤ overshoot (7 / 8 * 2 ^ m) (X ω) (Y ω)} := by
    rintro ω ⟨hx, hy⟩
    change 1 / 8 ≤ overshoot _ (X ω) (Y ω)
    rw [overshoot, ite_eq_left (by linarith)]
    exact le_max_of_le_left (by linarith [hy.1])
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end ExampleB

/-! ### The three theorems -/

/-- **Every smile of `Y` has partners with calibrating weights.** Let `Y > 0` have a law `ν` that no
two points carry, with a mean for `Y` and `log Y`. For every `τ > 0` there are laws of `X` and `V`
with densities, on compact intervals of positive numbers, such that the three laws are smiles with
calibrating weights. So `IsCalibratingWeight.integrable_potentials` applies to them, for example
with `R = μ ⊗ θ ⊗ ν`. The product `μ ⊗ θ ⊗ ν` itself is not calibrated, because `X` is random.

In the proof both laws are uniform on short intervals, `X` around the mean of `Y` and `V` around the
value of the VIX that prices the log contract if `X` is constant. -/
theorem exists_smiles_for_integrable_potentials {τ : ℝ} (hτ : 0 < τ) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (hpos : ∀ᵐ y ∂ν, 0 < y) (h₁ : Integrable (fun y ↦ y) ν)
    (h₂ : Integrable Real.log ν) (h₃ : ∀ y₁ y₂ : ℝ, ν {y₁, y₂} < 1) :
    ∃ (μ θ : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (ψ₁ ψ₂ : ℝ → ℝ), (μ ≪ volume ∧ θ ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ ∀ᵐ v ∂θ, v ∈ Icc a b) ∧
      IsSmile μ θ ν ∧ IsCalibratingWeight τ μ θ ν ψ₁ ψ₂ (1 / 2) := by
  obtain ⟨hm0, hJ⟩ := integral_log_lt_log_integral hpos h₁ h₂ fun y ↦ by simpa using h₃ y y
  obtain ⟨ψ₁, ψ₂, ε, hε, H⟩ := exists_isCalibratingWeight hτ hpos h₁ h₂ h₃
    (δ := 1 / 2) (by norm_num) (by norm_num)
  set m := ∫ y, y ∂ν
  set ℓ := ∫ y, Real.log y ∂ν
  set v₀ := √(2 / τ * (Real.log m - ℓ))
  have hv₀0 : 0 < v₀ := Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 hJ))
  -- the mean of `V²` for `X` uniform on `[m - η, m + η]`, and the centre of the law of `V`
  let μ (η : ℝ) : Measure ℝ := scaledUniform (m - η) (m + η) 0
  let W (η : ℝ) : ℝ := -(2 / τ) * (ℓ - ∫ x, Real.log x ∂μ η)
  let c (η : ℝ) : ℝ := √(W η - η ^ 2 / 3)
  have hlog : Tendsto (fun η ↦ ∫ x, Real.log x ∂μ η) (𝓝[>] 0) (𝓝 (Real.log m)) := by
    have hl : Tendsto (fun η ↦ Real.log (m - η)) (𝓝[>] 0) (𝓝 (Real.log m)) := by
      have : ContinuousAt (fun η ↦ Real.log (m - η)) 0 :=
        (continuousAt_const.sub continuousAt_id).log (by simpa using hm0.ne')
      simpa [ContinuousAt] using this.mono_left nhdsWithin_le_nhds
    have hr : Tendsto (fun η ↦ Real.log (m + η)) (𝓝[>] 0) (𝓝 (Real.log m)) := by
      have : ContinuousAt (fun η ↦ Real.log (m + η)) 0 :=
        (continuousAt_const.add continuousAt_id).log (by simpa using hm0.ne')
      simpa [ContinuousAt] using this.mono_left nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hr ?_ ?_ <;>
    · filter_upwards [Ioo_mem_nhdsGT hm0] with η hη
      have := isProbabilityMeasure_scaledUniform (a := m - η) (b := m + η) (by linarith [hη.1]) 0
      have hi : Integrable Real.log (μ η) := integrable_scaledUniform_zero
        (Real.continuousOn_log.mono fun x hx ↦ ((sub_pos.2 hη.2).trans_le hx.1).ne')
      have hx := ae_mem_scaledUniform_zero (m - η) (m + η)
      first
      | simpa using integral_mono_ae (integrable_const _) hi (hx.mono fun x hx ↦
          Real.log_le_log (sub_pos.2 hη.2) hx.1)
      | simpa using integral_mono_ae hi (integrable_const _) (hx.mono fun x hx ↦
          Real.log_le_log ((sub_pos.2 hη.2).trans_le hx.1) hx.2)
  have hW : Tendsto (fun η ↦ W η - η ^ 2 / 3) (𝓝[>] 0) (𝓝 (2 / τ * (Real.log m - ℓ))) := by
    have h : Tendsto (fun η : ℝ ↦ η ^ 2 / 3) (𝓝[>] 0) (𝓝 0) := by
      have : ContinuousAt (fun η : ℝ ↦ η ^ 2 / 3) 0 := by fun_prop
      simpa [ContinuousAt] using this.mono_left nhdsWithin_le_nhds
    convert ((hlog.const_sub ℓ).const_mul (-(2 / τ))).sub h using 2
    ring
  have hc : Tendsto c (𝓝[>] 0) (𝓝 v₀) := hW.sqrt
  -- a half-width `η` that is small enough
  have hr : 0 < min m (min (ε / 2) (v₀ / 2)) := by positivity
  have hη : ∀ᶠ η in 𝓝[>] (0 : ℝ), (0 < η ∧ η < min m (min (ε / 2) (v₀ / 2))) ∧
      dist (c η) v₀ < min (ε / 2) (v₀ / 2) := by
    filter_upwards [Ioo_mem_nhdsGT hr, Metric.tendsto_nhds.1 hc _ (hr.trans_le (min_le_right _ _))]
      with η h₁ h₂ using ⟨h₁, h₂⟩
  obtain ⟨η, ⟨hη0, hη1⟩, hη2⟩ := hη.exists
  have hηm := hη1.trans_le (min_le_left _ _)
  have hηε := hη1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hηv := hη1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hc₁, hc₂⟩ := abs_lt.1 (hη2.trans_le (min_le_left _ _))
  obtain ⟨hc₃, -⟩ := abs_lt.1 (hη2.trans_le (min_le_right _ _))
  have hcη : 0 < c η - η := by linarith
  have hμ := isProbabilityMeasure_scaledUniform (a := m - η) (b := m + η) (by linarith) 0
  have hθ := isProbabilityMeasure_scaledUniform (a := c η - η) (b := c η + η) (by linarith) 0
  have hx := ae_mem_scaledUniform_zero (m - η) (m + η)
  have hv := ae_mem_scaledUniform_zero (c η - η) (c η + η)
  refine ⟨μ η, scaledUniform (c η - η) (c η + η) 0, hμ, hθ, ψ₁, ψ₂,
    ⟨scaledUniform_absolutelyContinuous _ _ _, scaledUniform_absolutelyContinuous _ _ _⟩,
    ⟨min (m - η) (c η - η), lt_min (sub_pos.2 hηm) hcη, max (m + η) (c η + η),
      hx.mono fun x h ↦ ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩,
      hv.mono fun v h ↦ ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩⟩,
    H _ _ ?_ ?_ (hx.mono fun x h ↦ ?_) (hv.mono fun v h ↦ ?_)⟩
  · rw [integral_id_scaledUniform_zero (by linarith)]
    ring
  · have h : c η ^ 2 = W η - η ^ 2 / 3 := by
      refine Real.sq_sqrt (le_of_lt ?_)
      by_contra! h
      have : c η = 0 := Real.sqrt_eq_zero_of_nonpos h
      linarith
    rw [integral_sq_scaledUniform_zero (by linarith)]
    linear_combination h
  · exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩
  · exact abs_le.2 ⟨by linarith [h.1], by linarith [h.2]⟩

/-- **A law of least entropy without potentials.** For every `τ` there are smiles with densities, on
compact intervals of positive numbers, such that relative to `R = μ ⊗ θ ⊗ ν` a calibrated law of
least entropy exists and has no potentials. `S(X, V)` even stays in a compact subset of
`(problem τ hm).body`. So all hypotheses of `integrable_potentials` hold except the last one, that
some calibrated law of finite entropy charges every event that `μ ⊗ θ ⊗ ν` charges.

The obstruction is the reducibility of Beiglböck and Juillet, which Nutz and Wiesel (Remark 2.2)
point out for two marginals. The example shows that the constraint on the VIX does not remove it.

In the proof the smiles of `X` and of `Y` charge two disjoint intervals. The statement does not say
whether this can happen for smiles that charge one interval each. -/
theorem exists_isMinEntropy_without_potentials {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μ θ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (_ : IsProbabilityMeasure ν) (hm : IsSmile μ θ ν),
      (μ ≪ volume ∧ θ ≪ volume ∧ ν ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, x ∈ Icc a b) ∧ (∀ᵐ v ∂θ, v ∈ Icc a b) ∧ ∀ᵐ y ∂ν, y ∈ Icc a b) ∧
      (∃ N, IsCompact N ∧ N ⊆ (problem τ hm).body ∧
        ∀ᵐ x ∂μ, ∀ᵐ v ∂θ, (problem τ hm).S (x, v) ∈ N) ∧
      ∃ Q, IsMinEntropy (calibratedLaws τ μ θ ν) ((μ.prod θ).prod ν) Q ∧
        ¬∃ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ := by
  obtain ⟨B⟩ := nonempty_block hτ
  have H := exampleA_isLeak B
  obtain ⟨hμ, hθ, hν⟩ := B.isProbabilityMeasure_laws H
  have hm := B.isSmile H
  obtain ⟨hac, -, hvI, -⟩ := B.laws_ac_volume H
  obtain ⟨hx, hy⟩ := exampleA_ae_mem_Icc B
  obtain ⟨Q, hQ, -⟩ := existsUnique_isMinEntropy (τ := τ) hm
    ⟨_, B.law_mem H, B.klDiv_law_ne_top H⟩
  refine ⟨_, _, _, hμ, hθ, hν, hm, hac, ⟨min 1 B.v₀, lt_min one_pos B.v₀_pos, max 3 B.v₁, ?_, ?_,
    ?_⟩, exampleA_interior B hτ hm, Q, hQ, fun hpot ↦ ?_⟩
  · exact hx.mono fun x h ↦ ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  · exact hvI.mono fun v h ↦ ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩
  · exact hy.mono fun y h ↦ ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
  · have h := (potentials_tfae hτ hm (isEquivProd_prod _ _ _) hQ).out 3 2
    exact exampleA_pos B (h.1 hpot (exampleA_null B hQ.mem))

/-- **Potentials without an integrable `h`.** For every `τ` there are smiles with densities, where
the VIX lives on a compact interval of positive numbers and `X` and `Y` are unbounded, such that
relative to `R = μ ⊗ θ ⊗ ν` the calibrated law of least entropy exists and has potentials, but `h`
is not `ν`-integrable for any choice of them. So the existence of potentials does not give
integrability, and in `integrable_potentials` the bound on `X` cannot be left out.

Nothing is claimed here about the dual problem of this example. -/
theorem exists_potentials_not_integrable {τ : ℝ} (hτ : 0 < τ) :
    ∃ (μ θ ν : Measure ℝ) (_ : IsProbabilityMeasure μ) (_ : IsProbabilityMeasure θ)
      (_ : IsProbabilityMeasure ν) (_ : IsSmile μ θ ν),
      (μ ≪ volume ∧ θ ≪ volume ∧ ν ≪ volume) ∧
      (∃ a > 0, ∃ b, (∀ᵐ x ∂μ, a ≤ x) ∧ (∀ᵐ v ∂θ, v ∈ Icc a b) ∧ ∀ᵐ y ∂ν, a ≤ y) ∧
      (∀ c, 0 < μ (Ioi c) ∧ 0 < ν (Ioi c)) ∧
      ∃ Q, IsMinEntropy (calibratedLaws τ μ θ ν) ((μ.prod θ).prod ν) Q ∧
        (∃ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ) ∧
        ∀ f g h Δ Γ, IsPotential τ μ θ ν ((μ.prod θ).prod ν) Q f g h Δ Γ → ¬Integrable h ν := by
  obtain ⟨B⟩ := nonempty_block hτ
  obtain ⟨κ, hκ, H⟩ := exampleB_exists_isLeak B
  obtain ⟨hμ, hθ, hν⟩ := B.isProbabilityMeasure_laws H
  have hm := B.isSmile H
  obtain ⟨hac, hx, hvI, hy⟩ := B.laws_ac_volume H
  obtain ⟨Q, hQ, -⟩ := existsUnique_isMinEntropy (τ := τ) hm
    ⟨_, B.law_mem H, B.klDiv_law_ne_top H⟩
  have hQprob := (problem τ hm).isProbabilityMeasure_of_mem_laws (calibratedLaws_eq hm ▸ hQ.mem)
  refine ⟨_, _, _, hμ, hθ, hν, hm, hac, ⟨min 1 B.v₀, lt_min one_pos B.v₀_pos, B.v₁, ?_, ?_, ?_⟩,
    fun c ↦ ?_, Q, hQ, ?_, fun f g h Δ Γ hpot ↦ ?_⟩
  · exact hx.mono fun x h ↦ (min_le_left _ _).trans h
  · exact hvI.mono fun v h ↦ ⟨(min_le_right _ _).trans h.1, h.2⟩
  · exact hy.mono fun y h ↦ (min_le_left _ _).trans h
  · -- copy `n` lies above `c` for large `n`
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt c (one_lt_two : (1 : ℝ) < 2)
    have hw : 0 < weightB n := by unfold weightB; positivity
    obtain ⟨h₁, h₂⟩ := B.le_measure_Icc H n
    refine ⟨((ENNReal.ofReal_pos.2 hw).trans_le h₂).trans_le (measure_mono fun x hx ↦ ?_),
      ((ENNReal.ofReal_pos.2 (by positivity)).trans_le h₁).trans_le (measure_mono fun y hy ↦ ?_)⟩
    · exact hn.trans_le ((le_mul_of_one_le_right (by positivity) B.one_le_x₀).trans hx.1)
    · exact hn.trans_le hy.1
  · have hε (n k : ℕ) (h : n ≠ k) (_ : 0 < weightB n) (_ : 0 < weightB k) : 0 < leakB κ n k := by
      rw [leakB, ite_eq_right h]; exact mul_pos hκ (Real.exp_pos _)
    have h := (potentials_tfae hτ hm (isEquivProd_prod _ _ _) hQ).out 1 3
    exact h.1 ⟨_, B.law_mem H, B.klDiv_law_ne_top H, B.prod_ac_law H hε⟩
  obtain ⟨K, hK⟩ := exampleB_rare B hκ.le H
  -- from `{X < 7/4}` the index rarely reaches copy `m + 1`
  refine ((isPotential_iff hm).1 hpot).not_integrable_of_rare (A := {z | z.1 < 7 / 4})
    (J := fun m ↦ Icc (2 ^ (m + 1)) (3 / 2 * 2 ^ (m + 1))) (s := fun m ↦ 4 ^ (m + 1) / 2) (K := K)
    (c := 3 / 32) ?_ (fun m ↦ measurableSet_Icc)
    ?_ (by norm_num) (fun m ↦ ?_) fun m ↦ ?_
  · have h₁ := (B.le_measure_Icc H 0).2
    have h₂ : Icc (2 ^ 0 * B.x₀) (2 ^ 0 * B.x₁) ⊆ Iio (7 / 4) := fun x hx ↦ by
      have := B.x₁_le
      have := hx.2
      simp only [pow_zero, one_mul] at this
      exact mem_Iio.2 (by linarith)
    have h₃ : {z : ℝ × ℝ | z.1 < 7 / 4} = Iio (7 / 4) ×ˢ univ := by ext z; simp
    change 0 < ((B.xLaw weightB).prod B.vLaw) _
    rw [h₃, Measure.prod_prod, measure_univ, mul_one]
    refine lt_of_lt_of_le ?_ (h₁.trans (measure_mono h₂))
    simp [weightB]
  · refine (pairwise_disjoint_on _).2 fun m n hmn ↦ Set.disjoint_left.2 fun y hy hy' ↦ ?_
    have h₁ : (2 : ℝ) ^ (m + 1 + 1) ≤ 2 ^ (n + 1) := pow_le_pow_right₀ one_le_two (by lia)
    have h₂ : (0 : ℝ) < 2 ^ (m + 1) := by positivity
    have h₃ := hy.2
    have h₄ := hy'.1
    rw [pow_succ] at h₁
    linarith
  · have h₁ := (B.le_measure_Icc H (m + 1)).1
    have h₂ : weightB (m + 1) / 4 ≤ (B.yLaw weightB (leakB κ)).real
        (Icc (2 ^ (m + 1)) (3 / 2 * 2 ^ (m + 1))) :=
      (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 h₁
    have h₃ : weightB (m + 1) / 4 * (4 ^ (m + 1) / 2) = 3 / 32 := by
      have : (1 / 4 : ℝ) ^ (m + 1) * 4 ^ (m + 1) = 1 := by rw [← mul_pow]; norm_num
      rw [weightB]
      linear_combination (3 / 32) * this
    calc (3 / 32 : ℝ) = weightB (m + 1) / 4 * (4 ^ (m + 1) / 2) := h₃.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)
  · exact hK (m + 1) (by lia) Q hQ.mem

end MathFinLib.SpxVix
