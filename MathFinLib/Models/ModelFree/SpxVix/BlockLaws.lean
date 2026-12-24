/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Models.ModelFree.SpxVix.Potentials
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathFinLib.Probability.Analysis.MarginalIntegrals
import MathFinLib.Probability.Analysis.PrescribedMean
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Block laws: a family of calibrated laws with a known null set

Laws of `(X, V, Y)` that are calibrated to their own marginals in the sense of
`SpxVix.calibratedLaws`, have finite entropy relative to the product of these marginals, and for
which one can see which moves of the index they allow. They are built from copies of one block.

*The block.* `X` is uniform on `[x₀, x₁]`, `V` is uniform on `[v₀, v₁]`, `Y` lies in `[1, 3/2]`, and
its conditional law has a density between `1/2` and `3/2`. Such a block exists: the curve
`T(y) = (y, -(2/τ) log y)` is strictly convex, so the mean of `T(Y)` for the uniform law on
`[1, 3/2]` lies strictly above it. It is a point `S(5/4, v)` with `v > 0`, and for all `(x, v')` in
a small box `S(x, v')` is close to it, so it is the mean of `T(Y)` under a law with a density close
to `1` (`exists_kernel_integral_eq`).

*The copies.* Copy `n` is the same picture for index levels multiplied by `2 ^ n`: this changes the
log contract by a constant and the VIX not at all, so calibration is preserved. Copy `n` gets the
weight `w n`. With probability `ε n k` the index leaves copy `n` and lands in copy `k`. The
conditional law inside copy `n` is moved a little, so that the two conditional means are still
right.

*The bounds.* The law of copy `n` lies between two product laws (`Block.smul_prod_le_copyLaw`,
`Block.copyLaw_le_prod`), because the conditional law of `Y` has a density between `1/2` and `3/2`
and because `ε n k ≤ w k`. So the law of `Y` lies between `1/4` and `5/2` of the mixture
`Block.landingMix w` of uniform laws, and on copy `n` the density of the block law relative to the
product of its marginals is at most `10 / w n`.

## Main definitions

* `SpxVix.rescale τ n`: the affine map of the plane that takes copy `n` to copy `0`.
* `SpxVix.Block τ`: one block.
* `SpxVix.Block.law`, `SpxVix.Block.xLaw`, `SpxVix.Block.vLaw`, `SpxVix.Block.yLaw`: the law of a
  weighted family of copies with leaks, and its marginals.
* `SpxVix.Block.IsLeak`: the conditions on the weights and the leaks.

## Main results

* `SpxVix.nonempty_block`: blocks exist.
* `SpxVix.Block.isCoupling_law`, `SpxVix.Block.isSmile`: the marginals of the block law, and that
  they satisfy the standing assumptions on the smiles.
* `SpxVix.Block.law_mem`: the block law is calibrated.
* `SpxVix.Block.klDiv_law_le`, `SpxVix.Block.klDiv_law_ne_top`: its entropy is at most
  `log 10 - ∑ w n log (w n)`.
* `SpxVix.Block.prod_ac_law`: if the index can change between all copies of positive weight, the
  block law charges all that the product of its marginals charges.

## Tags

SPX, VIX, joint calibration, mixture, relative entropy, Markov kernel, barycentre, MSC 91G20,
MSC 94A17, MSC 60E05
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set
open scoped ENNReal

namespace MathFinLib.SpxVix

/-! ### Blocks and their copies -/

/-- The uniform law on `[2 ^ n * a, 2 ^ n * b]`. -/
noncomputable def scaledUniform (a b : ℝ) (n : ℕ) : Measure ℝ :=
  (volume[|Icc a b]).map fun x ↦ 2 ^ n * x

/-- Division of the index level by `2 ^ n`, in the plane of `(y, -(2/τ) log y)`. -/
noncomputable def rescale (τ : ℝ) (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1 / 2 ^ n, z.2 + 2 / τ * (n * Real.log 2))

@[fun_prop]
theorem measurable_rescale (τ : ℝ) (n : ℕ) : Measurable (rescale τ n) := by
  unfold rescale; fun_prop

/-- One block: intervals for `X` and `V`, and for each point `z` of the plane a law on `[1, 3/2]`
with a density between `1/2` and `3/2`. If `z` is within `r` of a point `S(x, v)` of the block,
`(Y, -(2/τ) log Y)` has the mean `z` under this law. `nonempty_block` proves that blocks exist. -/
structure Block (τ : ℝ) where
  /-- Lower end of the interval for `X`. -/
  x₀ : ℝ
  /-- Upper end of the interval for `X`. -/
  x₁ : ℝ
  /-- Lower end of the interval for `V`. -/
  v₀ : ℝ
  /-- Upper end of the interval for `V`. -/
  v₁ : ℝ
  /-- The room around the points `S(x, v)`. -/
  r : ℝ
  /-- The conditional law of `Y` with prescribed mean. -/
  L : Kernel (ℝ × ℝ) ℝ
  one_le_x₀ : 1 ≤ x₀
  x₀_lt_x₁ : x₀ < x₁
  x₁_le : x₁ ≤ 3 / 2
  v₀_pos : 0 < v₀
  v₀_lt_v₁ : v₀ < v₁
  r_pos : 0 < r
  isMarkovKernel_L : IsMarkovKernel L
  le_L (z : ℝ × ℝ) : ENNReal.ofReal (1 / 2) • scaledUniform 1 (3 / 2) 0 ≤ L z
  L_le (z : ℝ × ℝ) : L z ≤ ENNReal.ofReal (3 / 2) • scaledUniform 1 (3 / 2) 0
  integral_L {z : ℝ × ℝ} {x v : ℝ} : x ∈ Icc x₀ x₁ → v ∈ Icc v₀ v₁ →
    dist z (meanPoint τ (x, v)) ≤ r → ∫ y, curve τ y ∂L z = z

namespace Block

variable {τ : ℝ} (B : Block τ) (w : ℕ → ℝ) (ε : ℕ → ℕ → ℝ)

/-- The conditional law of `Y` in copy `n`, with prescribed mean `z`. -/
noncomputable def kernel (n : ℕ) : Kernel (ℝ × ℝ) ℝ :=
  (B.L.comap (rescale τ n) (measurable_rescale τ n)).map fun y ↦ 2 ^ n * y

/-- The law of `Y` that the leak from copy `n` to copy `k` uses: uniform on `2 ^ k * [1, 3/2]`. -/
noncomputable def landing (k : ℕ) : Measure ℝ := scaledUniform 1 (3 / 2) k

variable (τ) in
/-- The mean that the conditional law inside copy `n` must have at `(x, v)`, so that with the
leaks the mean is `S(x, v)`. -/
noncomputable def center (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (1 - ∑' k, ε n k)⁻¹ • (meanPoint τ z - ∑' k, ε n k • ∫ y, curve τ y ∂landing k)

@[fun_prop]
theorem measurable_center (n : ℕ) : Measurable (center τ ε n) := by
  have h : Measurable fun z ↦ meanPoint τ z - ∑' k, ε n k • ∫ y, curve τ y ∂landing k :=
    (measurable_meanPoint τ).sub_const _
  exact h.const_smul (1 - ∑' k, ε n k)⁻¹

/-- The law of `X`: copy `n` has the weight `w n`. -/
noncomputable def xLaw : Measure ℝ :=
  .sum fun n ↦ ENNReal.ofReal (w n) • scaledUniform B.x₀ B.x₁ n

/-- The law of `V`. -/
noncomputable def vLaw : Measure ℝ := volume[|Icc B.v₀ B.v₁]

/-- The joint law of `(X, V, Y)`: `X` starts in copy `n` with probability `w n`. Then `Y` lands in
copy `k` with probability `ε n k`, and otherwise stays in copy `n`. -/
noncomputable def law : Measure ((ℝ × ℝ) × ℝ) :=
  .sum fun n ↦ ENNReal.ofReal (w n) •
    (ENNReal.ofReal (1 - ∑' k, ε n k) • (((scaledUniform B.x₀ B.x₁ n).prod B.vLaw) ⊗ₘ
        (B.kernel n).comap (center τ ε n) (measurable_center ε n)) +
      .sum fun k ↦ ENNReal.ofReal (ε n k) •
        ((scaledUniform B.x₀ B.x₁ n).prod B.vLaw).prod (landing k))

/-- The law of `Y`. -/
noncomputable def yLaw : Measure ℝ := (B.law w ε).map Prod.snd

/-- Weights and leaks that give a calibrated law of finite entropy. -/
structure IsLeak : Prop where
  w_nonneg (n : ℕ) : 0 ≤ w n
  hasSum_w : HasSum w 1
  summable_mean : Summable fun n ↦ w n * 2 ^ n
  summable_entropy : Summable fun n ↦ w n * Real.log (w n)
  ε_nonneg (n k : ℕ) : 0 ≤ ε n k
  ε_le (n k : ℕ) : ε n k ≤ w k
  tsum_ε_le (n : ℕ) : ∑' k, ε n k ≤ 1 / 8
  summable_ε (n : ℕ) : Summable fun k ↦ ε n k * 2 ^ k
  dist_center_le (n : ℕ) {x v : ℝ} : x ∈ Icc B.x₀ B.x₁ → v ∈ Icc B.v₀ B.v₁ →
    dist (rescale τ n (center τ ε n (2 ^ n * x, v))) (meanPoint τ (x, v)) ≤ B.r

end Block

/-! ### The uniform laws and the curve -/

section Uniform

variable {a b : ℝ}

/-- Copy `0` is the uniform law on `[a, b]`, and the zero measure if `b ≤ a`. -/
theorem scaledUniform_zero (a b : ℝ) : scaledUniform a b 0 = volume[|Icc a b] := by
  simp [scaledUniform]

/-- The uniform law of copy `n` is the one of copy `0`, multiplied by `2 ^ n`. -/
theorem map_scaledUniform_zero (a b : ℝ) (n : ℕ) :
    (scaledUniform a b 0).map (fun x ↦ 2 ^ n * x) = scaledUniform a b n := by
  rw [scaledUniform_zero, scaledUniform]

/-- The uniform law on `[2 ^ n * a, 2 ^ n * b]` is a probability measure if `a < b`. -/
theorem isProbabilityMeasure_scaledUniform (hab : a < b) (n : ℕ) :
    IsProbabilityMeasure (scaledUniform a b n) := by
  have : IsProbabilityMeasure (volume[|Icc a b]) :=
    cond_isProbabilityMeasure_of_finite (by simp [hab]) (by simp)
  rw [scaledUniform]
  infer_instance

/-- The law `scaledUniform a b n` is carried by `2 ^ n * [a, b]`. -/
theorem ae_mem_scaledUniform (a b : ℝ) (n : ℕ) :
    ∀ᵐ x ∂scaledUniform a b n, x ∈ Icc (2 ^ n * a) (2 ^ n * b) := by
  refine (ae_map_iff (by fun_prop) measurableSet_Icc).2 ?_
  filter_upwards [ae_cond_mem measurableSet_Icc] with x hx
  have h : (0 : ℝ) < 2 ^ n := by positivity
  exact ⟨mul_le_mul_of_nonneg_left hx.1 h.le, mul_le_mul_of_nonneg_left hx.2 h.le⟩

/-- The uniform law on `[a, b]` is carried by `[a, b]`. -/
theorem ae_mem_scaledUniform_zero (a b : ℝ) : ∀ᵐ x ∂scaledUniform a b 0, x ∈ Icc a b := by
  simpa using ae_mem_scaledUniform a b 0

/-- A continuous function on `[a, b]` is integrable for the uniform law. -/
theorem integrable_scaledUniform_zero {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : ContinuousOn f (Icc a b)) : Integrable f (scaledUniform a b 0) := by
  rw [scaledUniform_zero]
  by_cases hab : a < b
  · exact hf.integrableOn_Icc.smul_measure (by simp [hab])
  · rw [cond_eq_zero_of_meas_eq_zero (by simp [not_lt.1 hab])]
    exact integrable_zero_measure

/-- The curve `T(y) = (y, -(2/τ) log y)` is continuous on `[a, b]` if `0 < a`. -/
theorem continuousOn_curve (τ : ℝ) (ha : 0 < a) : ContinuousOn (curve τ) (Icc a b) :=
  continuousOn_id.prodMk (continuousOn_const.mul
    (Real.continuousOn_log.mono fun _ hx ↦ (ha.trans_le hx.1).ne'))

/-- Let `Y` be positive almost surely, and let `Y` and `log Y` have a mean. Then `T(2 ^ n * Y)` has
a mean, and `rescale τ n` takes it to the mean of `T(Y)`, because `rescale τ n` is affine. -/
theorem rescale_integral_curve_map (τ : ℝ) (n : ℕ) {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hρ : ∀ᵐ y ∂ρ, 0 < y) (hi : Integrable (curve τ) ρ) :
    Integrable (curve τ) (ρ.map fun y ↦ 2 ^ n * y) ∧
      rescale τ n (∫ y, curve τ y ∂ρ.map fun y ↦ 2 ^ n * y) = ∫ y, curve τ y ∂ρ := by
  have h₁ : Integrable (fun y ↦ y) ρ := hi.fst
  have h₂ : Integrable (fun y ↦ -(2 / τ) * Real.log y) ρ := hi.snd
  have he : (fun y ↦ curve τ (2 ^ n * y)) =ᵐ[ρ] fun y ↦
      (2 ^ n * y, -(2 / τ) * Real.log y - 2 / τ * (n * Real.log 2)) := by
    filter_upwards [hρ] with y hy
    simp only [curve, Prod.mk.injEq, true_and]
    rw [Real.log_mul (by positivity) hy.ne', Real.log_pow]
    ring
  have hi₁ := h₁.const_mul (2 ^ n)
  have hi₂ := h₂.sub (integrable_const (2 / τ * (n * Real.log 2)))
  have hm : AEMeasurable (fun y : ℝ ↦ 2 ^ n * y) ρ := by fun_prop
  have hc := (measurable_curve τ).aestronglyMeasurable (μ := ρ.map fun y ↦ 2 ^ n * y)
  refine ⟨(integrable_map_measure hc hm).2 ((hi₁.prodMk hi₂).congr he.symm), ?_⟩
  rw [integral_map hm hc, integral_congr_ae he]
  have h₃ : ∫ y, curve τ y ∂ρ = (∫ y, y ∂ρ, ∫ y, -(2 / τ) * Real.log y ∂ρ) := integral_pair h₁ h₂
  have h₄ := integral_pair hi₁ hi₂
  simp only [Pi.sub_apply] at h₄
  rw [h₃, h₄, integral_const_mul, integral_sub h₂ (integrable_const _)]
  simp [rescale]

/-- `rescale τ n` is injective. -/
theorem rescale_injective (τ : ℝ) (n : ℕ) : Function.Injective (rescale τ n) := by
  rintro ⟨x, y⟩ ⟨x', y'⟩ h
  simpa [rescale] using h

/-- An integral with respect to the uniform law on `[a, b]`. -/
theorem integral_scaledUniform_zero (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂scaledUniform a b 0 = (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [scaledUniform_zero, ProbabilityTheory.cond, integral_smul_measure,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le,
    Real.volume_Icc, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.2 hab.le), smul_eq_mul]

/-- The mean of the uniform law on `[a, b]` is `(a + b) / 2`. -/
theorem integral_id_scaledUniform_zero (hab : a < b) :
    ∫ x, x ∂scaledUniform a b 0 = (a + b) / 2 := by
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [integral_scaledUniform_zero hab, integral_id]
  field_simp
  ring

/-- The mean square of the uniform law on `[a, b]` is `(a² + a b + b²) / 3`. -/
theorem integral_sq_scaledUniform_zero (hab : a < b) :
    ∫ x, x ^ 2 ∂scaledUniform a b 0 = (a ^ 2 + a * b + b ^ 2) / 3 := by
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  rw [integral_scaledUniform_zero hab, integral_pow]
  field_simp
  ring

/-- The uniform law on `[2 ^ n * a, 2 ^ n * b]` has a density. -/
theorem scaledUniform_absolutelyContinuous (a b : ℝ) (n : ℕ) : scaledUniform a b n ≪ volume := by
  have h₁ : scaledUniform a b n ≪ volume.map fun x : ℝ ↦ 2 ^ n * x :=
    cond_absolutelyContinuous.map (by fun_prop)
  refine h₁.trans ?_
  rw [Real.map_volume_mul_left (by positivity)]
  exact Measure.smul_absolutelyContinuous

/-- The uniform law on `[a, b]` with `0 < a` satisfies the standing assumptions, as the law of the
index at both dates and as the law of the VIX. -/
theorem isSmile_scaledUniform_zero (ha : 0 < a) :
    IsSmile (scaledUniform a b 0) (scaledUniform a b 0) (scaledUniform a b 0) := by
  have hpos : ∀ᵐ x ∂scaledUniform a b 0, 0 < x :=
    (ae_mem_scaledUniform_zero a b).mono fun x hx ↦ ha.trans_le hx.1
  have hid : Integrable (fun x ↦ x) (scaledUniform a b 0) :=
    integrable_scaledUniform_zero continuousOn_id
  have hlog : Integrable Real.log (scaledUniform a b 0) := integrable_scaledUniform_zero
    (Real.continuousOn_log.mono fun x hx ↦ (ha.trans_le hx.1).ne')
  refine ⟨hpos, hpos.mono fun x hx ↦ hx.le, hpos, hid, hlog,
    integrable_scaledUniform_zero (by fun_prop), hid, hlog, fun y₁ y₂ ↦ ?_⟩
  rw [scaledUniform_absolutelyContinuous a b 0 ((toFinite {y₁, y₂}).measure_zero volume)]
  exact one_pos

end Uniform

/-! ### One block -/

section OneBlock

/-- The barycentre of the uniform law on `[1, 3/2]` along the curve is a point `S(5/4, v)` with
`v > 0`, by strict convexity of `-(2/τ) log`. -/
theorem exists_meanPoint_eq {τ : ℝ} (hτ : 0 < τ) :
    ∃ v, 0 < v ∧ ∫ y, curve τ y ∂scaledUniform 1 (3 / 2) 0 = meanPoint τ (5 / 4, v) := by
  have hab : (1 : ℝ) < 3 / 2 := by norm_num
  have := isProbabilityMeasure_scaledUniform hab 0
  have hm := isSmile_scaledUniform_zero (b := 3 / 2) one_pos
  have hmean : ∫ y, y ∂scaledUniform 1 (3 / 2) 0 = 5 / 4 := by
    rw [integral_id_scaledUniform_zero hab]
    norm_num
  obtain ⟨-, hJ⟩ := integral_log_lt_log_integral hm.pos_X hm.integrable_X hm.integrable_log_X
    fun y ↦ by simpa using hm.three_points y y
  have h := integral_curve_eq_meanPoint hτ hm.integrable_X hm.integrable_log_X hJ.le
  rw [hmean] at h hJ
  exact ⟨_, Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.2 hJ)), h⟩

/-- **Blocks exist.** -/
theorem nonempty_block {τ : ℝ} (hτ : 0 < τ) : Nonempty (Block τ) := by
  have hab : (1 : ℝ) < 3 / 2 := by norm_num
  have := isProbabilityMeasure_scaledUniform hab 0
  have hc := continuousOn_curve (b := 3 / 2) τ one_pos
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨L, R, hR, hLm, hLb, hL⟩ := exists_kernel_integral_eq (T := curve τ)
    (measurable_curve τ).aestronglyMeasurable
    ⟨K, (ae_mem_scaledUniform_zero 1 (3 / 2)).mono hK⟩
    (nondegenerate_problem hτ (isSmile_scaledUniform_zero one_pos)) one_half_pos
  obtain ⟨v, hv, hm⟩ := exists_meanPoint_eq hτ
  rw [hm] at hL
  -- a small box of `(x, v)` around the barycentre
  have hcont : ContinuousAt (meanPoint τ) (5 / 4, v) := by
    have : ContinuousAt (fun z : ℝ × ℝ ↦ Real.log z.1) (5 / 4, v) :=
      continuousAt_fst.log (by norm_num)
    exact (continuousAt_fst.prodMk (this.const_mul _)).add
      (continuousAt_const.prodMk (continuousAt_snd.pow 2))
  obtain ⟨s, hs, hbox⟩ := Metric.continuousAt_iff.1 hcont (R / 2) (half_pos hR)
  have hs₁ : 0 < min (s / 2) (1 / 4) := by positivity
  have hs₂ : 0 < min (s / 2) (v / 2) := by positivity
  refine ⟨{
    x₀ := 5 / 4 - min (s / 2) (1 / 4)
    x₁ := 5 / 4 + min (s / 2) (1 / 4)
    v₀ := v - min (s / 2) (v / 2)
    v₁ := v + min (s / 2) (v / 2)
    r := R / 2
    L := L
    one_le_x₀ := by linarith [min_le_right (s / 2) (1 / 4)]
    x₀_lt_x₁ := by linarith
    x₁_le := by linarith [min_le_right (s / 2) (1 / 4)]
    v₀_pos := by linarith [min_le_right (s / 2) (v / 2)]
    v₀_lt_v₁ := by linarith
    r_pos := half_pos hR
    isMarkovKernel_L := hLm
    le_L := fun z ↦ by convert (hLb z).1 using 3; norm_num
    L_le := fun z ↦ by convert (hLb z).2 using 3; norm_num
    integral_L := fun {z x u} hx hu hz ↦ hL z ?_ }⟩
  have h₁ : dist x (5 / 4) ≤ s / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, min_le_left (s / 2) (1 / 4)]
  have h₂ : dist u v ≤ s / 2 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hu.1, hu.2, min_le_left (s / 2) (v / 2)]
  have h₃ : dist (x, u) (5 / 4, v) < s := (max_le h₁ h₂).trans_lt (half_lt_self hs)
  linarith [dist_triangle z (meanPoint τ (x, u)) (meanPoint τ (5 / 4, v)), hbox h₃]

end OneBlock

/-! ### The copies of a block -/

namespace Block

variable {τ : ℝ} (B : Block τ)

/-- The law of `Y` in copy `n` is the law of `2 ^ n * Y` in the block. -/
theorem kernel_apply (n : ℕ) (z : ℝ × ℝ) :
    B.kernel n z = (B.L (rescale τ n z)).map fun y ↦ 2 ^ n * y := by
  rw [kernel, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]

/-- Copy `n` of the block: the conditional laws have a density between `1/2` and `3/2`. -/
theorem kernel_bounds (n : ℕ) (z : ℝ × ℝ) :
    IsProbabilityMeasure (B.kernel n z) ∧
      ENNReal.ofReal (1 / 2) • landing n ≤ B.kernel n z ∧
      B.kernel n z ≤ ENNReal.ofReal (3 / 2) • landing n := by
  have := B.isMarkovKernel_L
  have hm : Measurable fun y : ℝ ↦ 2 ^ n * y := by fun_prop
  have h₁ := Measure.map_mono (B.le_L (rescale τ n z)) hm
  have h₂ := Measure.map_mono (B.L_le (rescale τ n z)) hm
  rw [Measure.map_smul _ hm.aemeasurable, map_scaledUniform_zero] at h₁ h₂
  rw [kernel_apply]
  exact ⟨inferInstance, h₁, h₂⟩

/-- Copy `n` of the block: the conditional means are right near the points `S(2 ^ n x, v)`. -/
theorem integral_kernel (n : ℕ) {z : ℝ × ℝ} {x v : ℝ} (hx : x ∈ Icc B.x₀ B.x₁)
    (hv : v ∈ Icc B.v₀ B.v₁) (hz : dist (rescale τ n z) (meanPoint τ (x, v)) ≤ B.r) :
    Integrable (curve τ) (B.kernel n z) ∧ ∫ y, curve τ y ∂B.kernel n z = z := by
  have := B.isMarkovKernel_L
  have hle := B.L_le (rescale τ n z)
  have hpos : ∀ᵐ y ∂B.L (rescale τ n z), 0 < y := by
    refine (Measure.absolutelyContinuous_of_le hle).ae_le (Measure.ae_smul_measure ?_ _)
    exact (ae_mem_scaledUniform_zero _ _).mono fun y hy ↦ one_pos.trans_le hy.1
  have hi : Integrable (curve τ) (B.L (rescale τ n z)) :=
    ((integrable_scaledUniform_zero (continuousOn_curve τ one_pos)).smul_measure
      ENNReal.ofReal_ne_top).mono_measure hle
  rw [kernel_apply]
  obtain ⟨h₁, h₂⟩ := rescale_integral_curve_map τ n hpos hi
  exact ⟨h₁, rescale_injective τ n (h₂.trans (B.integral_L hx hv hz))⟩

end Block

/-! ### Weighted sums of uniform laws -/

section ScaledUniform

variable {a b : ℝ}

/-- If `1 ≤ a`, the law `scaledUniform a b n` is carried by `[1, ∞)`. -/
theorem ae_one_le_scaledUniform (ha : 1 ≤ a) (n : ℕ) : ∀ᵐ x ∂scaledUniform a b n, 1 ≤ x := by
  filter_upwards [ae_mem_scaledUniform a b n] with x hx
  exact (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) ha).trans hx.1

variable {F : Type*} [NormedAddCommGroup F] {f : ℝ → F} {K : ℝ}

/-- A strongly measurable `f` with `‖f x‖ ≤ K x` on `[1, ∞)` is integrable under the uniform law on
`[2 ^ n * a, 2 ^ n * b]`, if `1 ≤ a < b`. The mean of `‖f‖` is at most `K 2 ^ n b`. -/
theorem integrable_scaledUniform_of_le (ha : 1 ≤ a) (hab : a < b) (hf : StronglyMeasurable f)
    (hK : ∀ x, 1 ≤ x → ‖f x‖ ≤ K * x) (n : ℕ) :
    Integrable f (scaledUniform a b n) ∧
      ∫ x, ‖f x‖ ∂scaledUniform a b n ≤ K * (2 ^ n * b) := by
  have := isProbabilityMeasure_scaledUniform hab n
  have hK0 : 0 ≤ K := by simpa using (norm_nonneg _).trans (hK 1 le_rfl)
  have h : ∀ᵐ x ∂scaledUniform a b n, ‖f x‖ ≤ K * (2 ^ n * b) := by
    filter_upwards [ae_mem_scaledUniform a b n, ae_one_le_scaledUniform ha n] with x hx hx₁
    exact (hK x hx₁).trans (mul_le_mul_of_nonneg_left hx.2 hK0)
  have hi := Integrable.of_bound hf.aestronglyMeasurable _ h
  refine ⟨hi, (integral_mono_ae hi.norm (integrable_const _) h).trans_eq ?_⟩
  simp

/-- A strongly measurable `f` with `‖f x‖ ≤ K x` on `[1, ∞)` is integrable under a weighted sum of
the uniform laws on `[2 ^ n * a, 2 ^ n * b]`, if `1 ≤ a < b`, the weights are nonnegative and the
weights times `2 ^ n` are summable. -/
theorem integrable_sum_scaledUniform (ha : 1 ≤ a) (hab : a < b) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n)
    (hs : Summable fun n ↦ c n * 2 ^ n) (hf : StronglyMeasurable f)
    (hK : ∀ x, 1 ≤ x → ‖f x‖ ≤ K * x) :
    Integrable f (.sum fun n ↦ ENNReal.ofReal (c n) • scaledUniform a b n) := by
  have h := integrable_scaledUniform_of_le ha hab hf hK
  refine integrable_sum_measure (fun n ↦ (h n).1.smul_measure ENNReal.ofReal_ne_top) ?_
  refine .of_nonneg_of_le (fun n ↦ integral_nonneg fun x ↦ norm_nonneg _) (fun n ↦ ?_)
    (hs.mul_right (K * b))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (hc n), smul_eq_mul]
  exact (mul_le_mul_of_nonneg_left (h n).2 (hc n)).trans_eq (by ring)

/-- On `[1, ∞)` the curve `T(x) = (x, -(2/τ) log x)` has linear growth. -/
theorem norm_curve_le (τ : ℝ) {x : ℝ} (hx : 1 ≤ x) : ‖curve τ x‖ ≤ (1 + |2 / τ|) * x := by
  have h₁ : ‖Real.log x‖ ≤ x := by
    rw [Real.norm_of_nonneg (Real.log_nonneg hx)]
    exact Real.log_le_self (by linarith)
  rw [curve, Prod.norm_mk, norm_mul, norm_neg, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)]
  have h₂ : 0 ≤ ‖(2 / τ : ℝ)‖ := norm_nonneg _
  rw [← Real.norm_eq_abs]
  exact max_le (by nlinarith) (by nlinarith)

end ScaledUniform

namespace Block

variable {τ : ℝ} (B : Block τ) {w : ℕ → ℝ} {ε : ℕ → ℕ → ℝ}

/-! ### Weights and leaks -/

/-- The leaks from a copy are summable. -/
theorem IsLeak.summable_leak {B : Block τ} (H : B.IsLeak w ε) (n : ℕ) : Summable (ε n) :=
  .of_nonneg_of_le (H.ε_nonneg n) (H.ε_le n) H.hasSum_w.summable

/-- The weights are at most `1`. -/
theorem IsLeak.weight_le_one {B : Block τ} (H : B.IsLeak w ε) (n : ℕ) : w n ≤ 1 :=
  le_hasSum H.hasSum_w n fun k _ ↦ H.w_nonneg k

/-- The weights add up to `1`, as extended nonnegative numbers. -/
theorem IsLeak.tsum_ofReal_weight {B : Block τ} (H : B.IsLeak w ε) :
    ∑' n, ENNReal.ofReal (w n) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg H.w_nonneg H.hasSum_w.summable, H.hasSum_w.tsum_eq,
    ENNReal.ofReal_one]

/-- The probability to stay and the probabilities to leave add up to `1`. -/
theorem IsLeak.ofReal_stay_add {B : Block τ} (H : B.IsLeak w ε) (n : ℕ) :
    ENNReal.ofReal (1 - ∑' k, ε n k) + ∑' k, ENNReal.ofReal (ε n k) = 1 := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (H.ε_nonneg n) (H.summable_leak n),
    ← ENNReal.ofReal_add (by linarith [H.tsum_ε_le n]) (tsum_nonneg (H.ε_nonneg n)),
    sub_add_cancel, ENNReal.ofReal_one]

/-! ### The pieces of the block law -/

/-- The law of `(X, V)` in copy `n`. -/
noncomputable def startLaw (n : ℕ) : Measure (ℝ × ℝ) := (scaledUniform B.x₀ B.x₁ n).prod B.vLaw

variable (ε) in
/-- The law of `(X, V, Y)` given that `X` is in copy `n` and that `Y` stays there. -/
noncomputable def stayLaw (n : ℕ) : Measure ((ℝ × ℝ) × ℝ) :=
  B.startLaw n ⊗ₘ (B.kernel n).comap (center τ ε n) (measurable_center ε n)

variable (ε) in
/-- The law of `(X, V, Y)` given that `X` is in copy `n`. -/
noncomputable def copyLaw (n : ℕ) : Measure ((ℝ × ℝ) × ℝ) :=
  ENNReal.ofReal (1 - ∑' k, ε n k) • B.stayLaw ε n +
    .sum fun k ↦ ENNReal.ofReal (ε n k) • (B.startLaw n).prod (landing k)

variable (w) in
/-- The mixture of the uniform laws on `2 ^ k * [1, 3/2]` with the weights `w k`. Up to a factor
between `1/4` and `5/2` this is the law of `Y`. -/
noncomputable def landingMix : Measure ℝ := .sum fun k ↦ ENNReal.ofReal (w k) • landing k

variable (w ε) in
/-- The block law is the mixture of the laws of its copies. -/
theorem law_eq_sum : B.law w ε = .sum fun n ↦ ENNReal.ofReal (w n) • B.copyLaw ε n := rfl

instance isProbabilityMeasure_landing (k : ℕ) : IsProbabilityMeasure (landing k) :=
  isProbabilityMeasure_scaledUniform (by norm_num) k

instance isProbabilityMeasure_vLaw : IsProbabilityMeasure B.vLaw :=
  cond_isProbabilityMeasure_of_finite (by simp [B.v₀_lt_v₁]) (by simp)

instance isProbabilityMeasure_copy (n : ℕ) : IsProbabilityMeasure (scaledUniform B.x₀ B.x₁ n) :=
  isProbabilityMeasure_scaledUniform B.x₀_lt_x₁ n

instance isProbabilityMeasure_startLaw (n : ℕ) : IsProbabilityMeasure (B.startLaw n) := by
  unfold startLaw
  infer_instance

instance sFinite_landingMix : SFinite (landingMix w) := by
  unfold landingMix
  infer_instance

instance isMarkovKernel_kernel (n : ℕ) : IsMarkovKernel (B.kernel n) :=
  ⟨fun z ↦ (B.kernel_bounds n z).1⟩

/-- Under the block law `(X, V)` has the product of its marginals as law. -/
theorem law_map_fst (H : B.IsLeak w ε) :
    (B.law w ε).map Prod.fst = (B.xLaw w).prod B.vLaw := by
  rw [law_eq_sum, xLaw, Measure.map_sum measurable_fst.aemeasurable, Measure.prod_sum_left]
  refine Measure.sum_congr fun n ↦ ?_
  rw [Measure.prod_smul_left, Measure.map_smul _ measurable_fst.aemeasurable]
  change _ = _ • B.startLaw n
  congr 1
  rw [copyLaw, Measure.map_add _ _ measurable_fst, Measure.map_smul _ measurable_fst.aemeasurable,
    Measure.map_sum measurable_fst.aemeasurable]
  have h (k : ℕ) : (ENNReal.ofReal (ε n k) • (B.startLaw n).prod (landing k)).map Prod.fst =
      ENNReal.ofReal (ε n k) • B.startLaw n := by
    rw [Measure.map_smul _ measurable_fst.aemeasurable, Measure.map_fst_prod, measure_univ,
      one_smul]
  have h' : (B.stayLaw ε n).map Prod.fst = B.startLaw n := Measure.fst_compProd _ _
  simp_rw [h, h']
  ext s hs
  rw [add_apply, Measure.sum_apply _ hs]
  simp only [smul_apply, smul_eq_mul]
  rw [ENNReal.tsum_mul_right, ← add_mul, H.ofReal_stay_add n, one_mul]

/-- The law of copy `n` is at least `1/4` of the product law under which `Y` is uniform on
`2 ^ n * [1, 3/2]`. -/
theorem smul_prod_le_copyLaw (H : B.IsLeak w ε) (n : ℕ) :
    ENNReal.ofReal (1 / 4) • (B.startLaw n).prod (landing n) ≤ B.copyLaw ε n := by
  have he := H.tsum_ε_le n
  calc _ ≤ ENNReal.ofReal (1 - ∑' k, ε n k) • ENNReal.ofReal (1 / 2) •
        (B.startLaw n).prod (landing n) := by
        rw [smul_smul, ← ENNReal.ofReal_mul (by linarith)]
        gcongr
        linarith
    _ ≤ ENNReal.ofReal (1 - ∑' k, ε n k) • B.stayLaw ε n := by
        gcongr
        exact smul_prod_le_compProd (ae_of_all _ fun z ↦ (B.kernel_bounds n (center τ ε n z)).2.1)
    _ ≤ _ := Measure.le_add_right le_rfl

/-- The law of copy `n` is at most a sum of product laws, with the leaks as weights: the law inside
the copy has a density of at most `3/2`. -/
theorem copyLaw_le {n : ℕ} (hε : ∀ k, 0 ≤ ε n k) : B.copyLaw ε n ≤
    ENNReal.ofReal (3 / 2) • (B.startLaw n).prod (landing n) +
      .sum fun k ↦ ENNReal.ofReal (ε n k) • (B.startLaw n).prod (landing k) := by
  have h₁ : ENNReal.ofReal (1 - ∑' k, ε n k) ≤ 1 :=
    ENNReal.ofReal_le_one.2 (sub_le_self _ (tsum_nonneg hε))
  have h₂ : B.stayLaw ε n ≤ ENNReal.ofReal (3 / 2) • (B.startLaw n).prod (landing n) :=
    compProd_le_smul_prod (ae_of_all _ fun z ↦ (B.kernel_bounds n _).2.2)
  rw [copyLaw]
  gcongr ?_ + _
  exact (Measure.le_iff'.2 fun s ↦ by simpa using mul_le_mul_left h₁ _).trans h₂

/-- The law of copy `n` is at most a product measure: what stays has a density of at most `3/2`, and
the leaks are at most the weights. -/
theorem copyLaw_le_prod (H : B.IsLeak w ε) (n : ℕ) :
    B.copyLaw ε n ≤ (B.startLaw n).prod (ENNReal.ofReal (3 / 2) • landing n + landingMix w) := by
  rw [Measure.prod_add, Measure.prod_smul_right, landingMix, Measure.prod_sum_right]
  refine (B.copyLaw_le (H.ε_nonneg n)).trans (add_le_add le_rfl (sum_measure_mono fun k ↦ ?_))
  rw [Measure.prod_smul_right]
  gcongr
  exact H.ε_le n k

/-- The law of `Y` is at least a quarter of the mixture of the uniform laws. -/
theorem smul_landingMix_le_yLaw (H : B.IsLeak w ε) :
    ENNReal.ofReal (1 / 4) • landingMix w ≤ B.yLaw w ε := by
  have h : ENNReal.ofReal (1 / 4) • landingMix w = (Measure.sum fun n ↦ ENNReal.ofReal (w n) •
      ENNReal.ofReal (1 / 4) • (B.startLaw n).prod (landing n)).map Prod.snd := by
    rw [Measure.map_sum measurable_snd.aemeasurable]
    ext s hs
    simp only [landingMix, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul, smul_apply, Measure.sum_apply _ hs, smul_eq_mul,
      ← ENNReal.tsum_mul_left]
    exact tsum_congr fun n ↦ by ring
  rw [h, yLaw, law_eq_sum]
  refine Measure.map_mono (sum_measure_mono fun n ↦ ?_) measurable_snd
  gcongr
  exact B.smul_prod_le_copyLaw H n

/-- The law of `Y` is at most `5/2` of the mixture of the uniform laws. -/
theorem yLaw_le_smul_landingMix (H : B.IsLeak w ε) :
    B.yLaw w ε ≤ ENNReal.ofReal (5 / 2) • landingMix w := by
  have h : ENNReal.ofReal (5 / 2) • landingMix w = (Measure.sum fun n ↦ ENNReal.ofReal (w n) •
      (B.startLaw n).prod (ENNReal.ofReal (3 / 2) • landing n + landingMix w)).map Prod.snd := by
    rw [Measure.map_sum measurable_snd.aemeasurable]
    ext s hs
    simp only [landingMix, Measure.map_smul _ measurable_snd.aemeasurable, Measure.map_snd_prod,
      measure_univ, one_smul, smul_apply, add_apply, Measure.sum_apply _ hs, smul_eq_mul, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, H.tsum_ofReal_weight, one_mul,
      show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, ENNReal.ofReal_add (by norm_num) zero_le_one,
      ENNReal.ofReal_one, add_mul, one_mul, ← ENNReal.tsum_mul_left]
    congr 1
    exact tsum_congr fun n ↦ by ring
  rw [h, yLaw, law_eq_sum]
  refine Measure.map_mono (sum_measure_mono fun n ↦ ?_) measurable_snd
  gcongr
  exact B.copyLaw_le_prod H n

/-- The law of `Y` is absolutely continuous with respect to the mixture of the uniform laws. -/
theorem yLaw_ac_landingMix (H : B.IsLeak w ε) : B.yLaw w ε ≪ landingMix w :=
  (Measure.absolutelyContinuous_of_le (B.yLaw_le_smul_landingMix H)).trans
    Measure.smul_absolutelyContinuous

/-! ### The laws of `X`, `V` and `Y` -/

/-- The laws of `X`, `V` and `Y` are probability laws. -/
theorem isProbabilityMeasure_laws (H : B.IsLeak w ε) :
    IsProbabilityMeasure (B.xLaw w) ∧ IsProbabilityMeasure B.vLaw ∧
      IsProbabilityMeasure (B.yLaw w ε) := by
  have h₁ : IsProbabilityMeasure (B.xLaw w) := ⟨by
    simp only [xLaw, Measure.sum_apply _ .univ, smul_apply, measure_univ, smul_eq_mul, mul_one,
      H.tsum_ofReal_weight]⟩
  have h₂ : IsProbabilityMeasure ((B.law w ε).map Prod.fst) := by
    rw [B.law_map_fst H]
    infer_instance
  have h₃ : IsProbabilityMeasure (B.law w ε) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).1 h₂
  exact ⟨h₁, inferInstance, (Measure.isProbabilityMeasure_map_iff measurable_snd.aemeasurable).2 h₃⟩

/-- The block law has the marginals `xLaw`, `vLaw`, `yLaw`. -/
theorem isCoupling_law (H : B.IsLeak w ε) :
    IsCoupling (B.xLaw w) B.vLaw (B.yLaw w ε) (B.law w ε) := by
  obtain ⟨h₁, h₂, -⟩ := B.isProbabilityMeasure_laws H
  refine ⟨?_, ?_, rfl⟩
  · have h := congrArg (Measure.map Prod.fst) (B.law_map_fst H)
    rwa [Measure.map_map measurable_fst measurable_fst, Measure.map_fst_prod, measure_univ,
      one_smul] at h
  · have h := congrArg (Measure.map Prod.snd) (B.law_map_fst H)
    rwa [Measure.map_map measurable_snd measurable_fst, Measure.map_snd_prod, measure_univ,
      one_smul] at h

/-- Copy `n` gives the law of `Y` at least the mass `w n / 4`, spread uniformly. -/
theorem smul_landing_le_yLaw (H : B.IsLeak w ε) (n : ℕ) :
    ENNReal.ofReal (w n / 4) • landing n ≤ B.yLaw w ε := by
  refine le_trans ?_ (B.smul_landingMix_le_yLaw H)
  rw [div_eq_inv_mul, ← one_div, ENNReal.ofReal_mul (by norm_num), ← smul_smul]
  gcongr
  exact Measure.le_sum (fun k ↦ ENNReal.ofReal (w k) • landing k) n

/-- So `Y` is in `2 ^ n [1, 3/2]` with probability at least `w n / 4`, and `X` in
`2 ^ n [x₀, x₁]` with probability at least `w n`. -/
theorem le_measure_Icc (H : B.IsLeak w ε) (n : ℕ) :
    ENNReal.ofReal (w n / 4) ≤ B.yLaw w ε (Icc (2 ^ n) (3 / 2 * 2 ^ n)) ∧
      ENNReal.ofReal (w n) ≤ B.xLaw w (Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁)) := by
  have h₁ : landing n (Icc (2 ^ n) (3 / 2 * 2 ^ n)) = 1 := by
    rw [← mem_ae_iff_prob_eq_one measurableSet_Icc]
    filter_upwards [ae_mem_scaledUniform 1 (3 / 2) n] with y hy
    rwa [mul_one, mul_comm _ (3 / 2 : ℝ)] at hy
  have h₂ : scaledUniform B.x₀ B.x₁ n (Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁)) = 1 :=
    (mem_ae_iff_prob_eq_one measurableSet_Icc).1 (ae_mem_scaledUniform _ _ n)
  constructor
  · simpa [h₁] using B.smul_landing_le_yLaw H n (Icc (2 ^ n) (3 / 2 * 2 ^ n))
  · have h := Measure.le_sum (fun k ↦ ENNReal.ofReal (w k) • scaledUniform B.x₀ B.x₁ k) n
      (Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁))
    rwa [smul_apply, h₂, smul_eq_mul, mul_one] at h

/-- The three laws have densities, and the index stays above `1`. -/
theorem laws_ac_volume (H : B.IsLeak w ε) :
    (B.xLaw w ≪ volume ∧ B.vLaw ≪ volume ∧ B.yLaw w ε ≪ volume) ∧
      (∀ᵐ x ∂B.xLaw w, 1 ≤ x) ∧ (∀ᵐ v ∂B.vLaw, v ∈ Icc B.v₀ B.v₁) ∧
      ∀ᵐ y ∂B.yLaw w ε, 1 ≤ y := by
  have hY := B.yLaw_ac_landingMix H
  refine ⟨⟨?_, cond_absolutelyContinuous, hY.trans ?_⟩, ?_, ae_cond_mem measurableSet_Icc,
    hY.ae_le ?_⟩
  · exact Measure.absolutelyContinuous_sum_left fun n ↦
      Measure.smul_absolutelyContinuous.trans (scaledUniform_absolutelyContinuous _ _ n)
  · exact Measure.absolutelyContinuous_sum_left fun n ↦
      Measure.smul_absolutelyContinuous.trans (scaledUniform_absolutelyContinuous _ _ n)
  · exact Measure.ae_sum_iff.2 fun n ↦
      Measure.ae_smul_measure (ae_one_le_scaledUniform B.one_le_x₀ n) _
  · exact Measure.ae_sum_iff.2 fun n ↦
      Measure.ae_smul_measure (ae_one_le_scaledUniform le_rfl n) _

/-- A strongly measurable `f` with `‖f x‖ ≤ K x` on `[1, ∞)` is integrable under the laws of `X`
and `Y`. -/
theorem integrable_laws_of_le (H : B.IsLeak w ε) {F : Type*} [NormedAddCommGroup F] {f : ℝ → F}
    (hf : StronglyMeasurable f) {K : ℝ} (hK : ∀ x, 1 ≤ x → ‖f x‖ ≤ K * x) :
    Integrable f (B.xLaw w) ∧ Integrable f (B.yLaw w ε) :=
  ⟨integrable_sum_scaledUniform B.one_le_x₀ B.x₀_lt_x₁ H.w_nonneg H.summable_mean hf hK,
    ((integrable_sum_scaledUniform le_rfl (by norm_num) H.w_nonneg H.summable_mean hf
      hK).smul_measure ENNReal.ofReal_ne_top).mono_measure (B.yLaw_le_smul_landingMix H)⟩

/-- The three laws satisfy the standing assumptions. -/
theorem isSmile (H : B.IsLeak w ε) : IsSmile (B.xLaw w) B.vLaw (B.yLaw w ε) := by
  obtain ⟨⟨-, -, hY⟩, hx, hv, hy⟩ := B.laws_ac_volume H
  have hid := B.integrable_laws_of_le H (K := 1) (f := fun x ↦ x) stronglyMeasurable_id
    (fun x hx ↦ by rw [Real.norm_of_nonneg (by linarith), one_mul])
  have hlog := B.integrable_laws_of_le H Real.measurable_log.stronglyMeasurable
    (fun x hx ↦ by
      rw [Real.norm_of_nonneg (Real.log_nonneg hx), one_mul]
      exact Real.log_le_self (by linarith))
  refine ⟨hx.mono fun x h ↦ by linarith, hv.mono fun v h ↦ B.v₀_pos.le.trans h.1,
    hy.mono fun y h ↦ by linarith, hid.1, hlog.1, ?_, hid.2, hlog.2, fun y₁ y₂ ↦ ?_⟩
  · refine .of_bound (by fun_prop) (B.v₁ ^ 2) (hv.mono fun v h ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg v)]
    exact pow_le_pow_left₀ (B.v₀_pos.le.trans h.1) h.2 2
  · rw [hY ((toFinite {y₁, y₂}).measure_zero volume)]
    exact one_pos

/-! ### Calibration -/

/-- In copy `n` the level `x / 2 ^ n` and the VIX are in the intervals of the block. -/
theorem ae_mem_startLaw (n : ℕ) :
    ∀ᵐ z ∂B.startLaw n, z.1 / 2 ^ n ∈ Icc B.x₀ B.x₁ ∧ z.2 ∈ Icc B.v₀ B.v₁ := by
  have h₁ : ∀ᵐ z ∂B.startLaw n, z.1 ∈ Icc (2 ^ n * B.x₀) (2 ^ n * B.x₁) :=
    measurePreserving_fst.quasiMeasurePreserving.ae (ae_mem_scaledUniform _ _ n)
  have h₂ : ∀ᵐ z ∂B.startLaw n, z.2 ∈ Icc B.v₀ B.v₁ :=
    measurePreserving_snd.quasiMeasurePreserving.ae (ae_cond_mem measurableSet_Icc)
  have h : (0 : ℝ) < 2 ^ n := by positivity
  filter_upwards [h₁, h₂] with z hz hz'
  exact ⟨⟨(le_div_iff₀' h).2 hz.1, (div_le_iff₀' h).2 hz.2⟩, hz'⟩

/-- `T(Y)` is integrable under the uniform law on `2 ^ k * [1, 3/2]`, and the norm of its mean is at
most `(1 + |2 / τ|) (3/2) 2 ^ k`. -/
theorem integrable_curve_landing (τ : ℝ) (k : ℕ) :
    Integrable (curve τ) (landing k) ∧
      ‖∫ y, curve τ y ∂landing k‖ ≤ (1 + |2 / τ|) * (3 / 2) * 2 ^ k := by
  have h := integrable_scaledUniform_of_le le_rfl (by norm_num : (1 : ℝ) < 3 / 2)
    (measurable_curve τ).stronglyMeasurable (fun x hx ↦ norm_curve_le τ hx) k
  exact ⟨h.1, (norm_integral_le_integral_norm _).trans (h.2.trans_eq (by ring))⟩

private theorem integrable_meanPoint_startLaw (n : ℕ) :
    Integrable (meanPoint τ) (B.startLaw n) := by
  have h₁ := (integrable_scaledUniform_of_le B.one_le_x₀ B.x₀_lt_x₁
    (measurable_curve τ).stronglyMeasurable (fun x hx ↦ norm_curve_le τ hx) n).1
  have h₂ : Integrable (fun v ↦ ((0 : ℝ), v ^ 2)) B.vLaw := by
    refine .of_bound (by fun_prop) (B.v₁ ^ 2) ?_
    filter_upwards [ae_cond_mem measurableSet_Icc] with v hv
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _), Real.norm_of_nonneg (sq_nonneg v)]
    exact pow_le_pow_left₀ (B.v₀_pos.le.trans hv.1) hv.2 2
  exact (h₁.comp_fst B.vLaw).add (h₂.comp_snd (scaledUniform B.x₀ B.x₁ n))

/-- `T(Y) - S(X, V)` is integrable under the law of each copy. -/
theorem integrable_copyLaw (H : B.IsLeak w ε) (n : ℕ) :
    Integrable (fun ω ↦ curve τ ω.2 - meanPoint τ ω.1) (B.copyLaw ε n) := by
  have : IsProbabilityMeasure (landingMix w) := ⟨by
    simp only [landingMix, Measure.sum_apply _ .univ, smul_apply, measure_univ, smul_eq_mul,
      mul_one, H.tsum_ofReal_weight]⟩
  have := Measure.smul_finite (landing n) (ENNReal.ofReal_ne_top (r := 3 / 2))
  have hi : Integrable (curve τ) (ENNReal.ofReal (3 / 2) • landing n + landingMix w) :=
    ((integrable_curve_landing τ n).1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (integrable_sum_scaledUniform le_rfl (by norm_num) H.w_nonneg H.summable_mean
        (measurable_curve τ).stronglyMeasurable fun x hx ↦ norm_curve_le τ hx)
  exact ((hi.comp_snd _).sub ((B.integrable_meanPoint_startLaw n).comp_fst _)).mono_measure
    (B.copyLaw_le_prod H n)

/-- **Calibration of one copy**: the mean of `T(Y) - S(X, V)` over an event in `(X, V)` is zero.
What the leaks add to the mean is what `center` takes away. -/
theorem setIntegral_copyLaw (H : B.IsLeak w ε) (n : ℕ) {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ∫ ω in Prod.fst ⁻¹' A, (curve τ ω.2 - meanPoint τ ω.1) ∂B.copyLaw ε n = 0 := by
  have hf := B.integrable_copyLaw H n
  have hA' : MeasurableSet (Prod.fst ⁻¹' A : Set ((ℝ × ℝ) × ℝ)) := measurable_fst hA
  have he := H.tsum_ε_le n
  set e := ∑' k, ε n k with he_def
  have hS := B.integrable_meanPoint_startLaw n
  set m : ℕ → ℝ × ℝ := fun k ↦ ∫ y, curve τ y ∂landing k with hm
  have hsum : Summable fun k ↦ ε n k • m k := by
    refine .of_norm_bounded ((H.summable_ε n).mul_left ((1 + |2 / τ|) * (3 / 2))) fun k ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (H.ε_nonneg n k)]
    exact (mul_le_mul_of_nonneg_left (integrable_curve_landing τ k).2 (H.ε_nonneg n k)).trans_eq
      (by ring)
  rw [copyLaw] at hf ⊢
  obtain ⟨hf₁, hf₂⟩ := integrable_add_measure.1 hf
  have hf₁' : Integrable (fun ω ↦ curve τ ω.2 - meanPoint τ ω.1) (B.stayLaw ε n) :=
    (integrable_smul_measure (by simpa using by linarith) ENNReal.ofReal_ne_top).1 hf₁
  -- the part that stays
  have h₁ : (1 - e) • ∫ ω in Prod.fst ⁻¹' A, (curve τ ω.2 - meanPoint τ ω.1) ∂B.stayLaw ε n =
      e • ∫ z in A, meanPoint τ z ∂B.startLaw n -
        (B.startLaw n).real A • ∑' k, ε n k • m k := by
    rw [stayLaw, setIntegral_fst_compProd hf₁' hA, ← integral_smul, ← integral_smul,
      ← setIntegral_const, ← integral_sub (f := fun z ↦ e • meanPoint τ z)
        (hS.integrableOn.smul e) (integrable_const _)]
    refine setIntegral_congr_ae hA ?_
    filter_upwards [B.ae_mem_startLaw n] with z hz _
    have hz' : (2 ^ n * (z.1 / 2 ^ n), z.2) = z := by
      rw [mul_div_cancel₀ _ (by positivity)]
    have hd := H.dist_center_le n hz.1 hz.2
    rw [hz'] at hd
    obtain ⟨hi, hc⟩ := B.integral_kernel n hz.1 hz.2 hd
    rw [Kernel.comap_apply, integral_sub hi (integrable_const _), hc, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, smul_sub, center,
      smul_inv_smul₀ (by linarith : 1 - e ≠ 0), sub_smul, one_smul]
    abel
  -- the leaks
  have h₂ : ∫ ω in Prod.fst ⁻¹' A, (curve τ ω.2 - meanPoint τ ω.1)
        ∂Measure.sum (fun k ↦ ENNReal.ofReal (ε n k) • (B.startLaw n).prod (landing k)) =
      (B.startLaw n).real A • ∑' k, ε n k • m k - e • ∫ z in A, meanPoint τ z ∂B.startLaw n := by
    refine (hasSum_setIntegral_sum_smul (H.ε_nonneg n) hf₂ hA').unique ?_
    refine ((hsum.hasSum.const_smul ((B.startLaw n).real A)).sub
      ((H.summable_leak n).hasSum.smul_const (∫ z in A, meanPoint τ z ∂B.startLaw n))).congr_fun
        fun k ↦ ?_
    have hi := (integrable_curve_landing τ k).1
    have hi' : Integrable (fun ω : (ℝ × ℝ) × ℝ ↦ curve τ ω.2 - meanPoint τ ω.1)
        (B.startLaw n ⊗ₘ Kernel.const _ (landing k)) := by
      rw [Measure.compProd_const]
      exact (hi.comp_snd _).sub (hS.comp_fst _)
    rw [← Measure.compProd_const, setIntegral_fst_compProd hi' hA]
    simp only [Kernel.const_apply]
    simp_rw [integral_sub hi (integrable_const _)]
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_sub (integrable_const _) hS.integrableOn, setIntegral_const, smul_sub,
      smul_comm (ε n k), measureReal_def]
  rw [Measure.restrict_add, integral_add_measure hf₁.integrableOn hf₂.integrableOn, h₂,
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal (by linarith), ← he_def, h₁]
  abel

/-- **The block law is calibrated.** -/
theorem law_mem (H : B.IsLeak w ε) :
    B.law w ε ∈ calibratedLaws τ (B.xLaw w) B.vLaw (B.yLaw w ε) := by
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  have hc := B.isCoupling_law H
  have hm := B.isSmile H
  rw [calibratedLaws_eq hm]
  refine ⟨hc, fun A hA ↦ ?_⟩
  have hi : Integrable (fun ω ↦ curve τ ω.2 - meanPoint τ ω.1) (B.law w ε) :=
    (problem τ hm).integrable_T_sub_S hc
  change ∫ ω in Prod.fst ⁻¹' A, (curve τ ω.2 - meanPoint τ ω.1) ∂B.law w ε = 0
  rw [law_eq_sum] at hi ⊢
  refine (hasSum_setIntegral_sum_smul H.w_nonneg hi (measurable_fst hA)).unique ?_
  refine hasSum_zero.congr_fun fun n ↦ ?_
  rw [B.setIntegral_copyLaw H n hA, smul_zero]

/-! ### Entropy and null sets -/

/-- The product of the marginals is the mixture of the products over the copies of `X`. -/
theorem prod_eq_sum (w : ℕ → ℝ) (ρ : Measure ℝ) [SFinite ρ] :
    ((B.xLaw w).prod B.vLaw).prod ρ =
      .sum fun n ↦ ENNReal.ofReal (w n) • (B.startLaw n).prod ρ := by
  rw [xLaw, Measure.prod_sum_left, Measure.prod_sum_left]
  simp_rw [Measure.prod_smul_left]
  rfl

/-- The number `n` with `2 ^ n ≤ x < 2 ^ (n + 1)`, for `1 ≤ x`. -/
private noncomputable def copyIndex (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊

private theorem measurable_comp_copyIndex (f : ℕ → ℝ) : Measurable fun x ↦ f (copyIndex x) :=
  (measurable_from_nat (f := fun n ↦ f (Nat.log 2 n))).comp Nat.measurable_floor

private theorem ae_copyIndex_eq (n : ℕ) : ∀ᵐ x ∂scaledUniform B.x₀ B.x₁ n, copyIndex x = n := by
  filter_upwards [ae_mem_scaledUniform B.x₀ B.x₁ n] with x hx
  have h : (0 : ℝ) < 2 ^ n := by positivity
  have h₁ : 2 ^ n ≤ x := (le_mul_of_one_le_right h.le B.one_le_x₀).trans hx.1
  have h₂ : x < 2 ^ (n + 1) := by
    refine hx.2.trans_lt ?_
    rw [pow_succ]
    exact mul_lt_mul_of_pos_left (B.x₁_le.trans_lt (by norm_num)) h
  refine Nat.log_eq_of_pow_le_of_lt_pow (Nat.le_floor (by exact_mod_cast h₁)) ?_
  exact (Nat.floor_lt (h.le.trans h₁)).2 (by exact_mod_cast h₂)

/-- The density of the block law relative to the product of its marginals is at most `10 / w n` on
copy `n`. -/
private theorem law_le_withDensity (H : B.IsLeak w ε) :
    B.law w ε ≤ (((B.xLaw w).prod B.vLaw).prod (B.yLaw w ε)).withDensity
      fun ω ↦ ENNReal.ofReal (10 / w (copyIndex ω.1.1)) := by
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  rw [law_eq_sum, prod_eq_sum, withDensity_sum]
  refine sum_measure_mono fun n ↦ ?_
  rw [withDensity_smul_measure]
  rcases (H.w_nonneg n).eq_or_lt with h | h
  · simp [← h]
  gcongr
  -- on copy `n` the bound is a constant
  have hD : (fun ω : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal (10 / w (copyIndex ω.1.1)))
      =ᵐ[(B.startLaw n).prod (B.yLaw w ε)] fun _ ↦ ENNReal.ofReal (10 / w n) := by
    have h₁ : ∀ᵐ ω ∂(B.startLaw n).prod (B.yLaw w ε), copyIndex ω.1.1 = n :=
      (measurePreserving_fst.comp measurePreserving_fst).quasiMeasurePreserving.ae
        (B.ae_copyIndex_eq n)
    filter_upwards [h₁] with ω hω
    rw [hω]
  rw [withDensity_congr_ae hD, withDensity_const, ← Measure.prod_smul_right]
  refine (B.copyLaw_le_prod H n).trans (Measure.prod_mono le_rfl ?_)
  have h₁ : ENNReal.ofReal (3 / 2) • landing n ≤ ENNReal.ofReal (6 / w n) • B.yLaw w ε := by
    grw [← B.smul_landing_le_yLaw H n]
    rw [smul_smul, ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg (fun c ↦ ENNReal.ofReal c • landing n) ?_)
    field_simp
    norm_num
  have h₂ : landingMix w ≤ ENNReal.ofReal 4 • B.yLaw w ε := by
    grw [← B.smul_landingMix_le_yLaw H]
    rw [smul_smul, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  refine (add_le_add h₁ h₂).trans ?_
  rw [← add_smul, ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  gcongr
  rw [show (10 : ℝ) = 6 + 4 by norm_num, add_div]
  gcongr
  exact (le_div_iff₀ h).2 (by linarith [H.weight_le_one n])

/-- **A bound for the entropy of the block law** relative to the product of its marginals:
`log 10` plus the entropy of the weights. -/
theorem klDiv_law_le (H : B.IsLeak w ε) :
    klDiv (B.law w ε) (((B.xLaw w).prod B.vLaw).prod (B.yLaw w ε)) ≤
      ENNReal.ofReal (Real.log 10 - ∑' n, w n * Real.log (w n)) := by
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  have hc := B.isCoupling_law H
  have := hc.isProbabilityMeasure
  have hD := measurable_comp_copyIndex fun n ↦ 10 / w n
  have hD' : Measurable fun x ↦ ENNReal.ofReal (Real.posLog (10 / w (copyIndex x))) := by
    fun_prop
  refine (klDiv_le_lintegral_posLog (hD.comp (by fun_prop)).aemeasurable
    (B.law_le_withDensity H)).trans_eq ?_
  have h₁ : ∫⁻ ω, ENNReal.ofReal (Real.posLog (10 / w (copyIndex ω.1.1))) ∂B.law w ε =
      ∫⁻ x, ENNReal.ofReal (Real.posLog (10 / w (copyIndex x))) ∂B.xLaw w := by
    rw [← hc.map_X, lintegral_map hD' (by fun_prop)]
  have h₂ (n : ℕ) : ∫⁻ x, ENNReal.ofReal (Real.posLog (10 / w (copyIndex x)))
      ∂ENNReal.ofReal (w n) • scaledUniform B.x₀ B.x₁ n =
        ENNReal.ofReal (Real.log 10 * w n - w n * Real.log (w n)) := by
    rw [lintegral_smul_measure, lintegral_congr_ae (g := fun _ ↦
      ENNReal.ofReal (Real.posLog (10 / w n))) ((B.ae_copyIndex_eq n).mono fun x hx ↦ by
        simp only [hx]), lintegral_const, measure_univ, mul_one, smul_eq_mul,
      ← ENNReal.ofReal_mul (H.w_nonneg n)]
    congr 1
    rcases (H.w_nonneg n).eq_or_lt with h | h
    · simp [← h]
    · have h₃ : 1 ≤ 10 / w n := (le_div_iff₀ h).2 (by linarith [H.weight_le_one n])
      rw [Real.posLog_eq_log (h₃.trans (le_abs_self _)), Real.log_div (by norm_num) h.ne']
      ring
  have hs := (H.hasSum_w.mul_left (Real.log 10)).sub H.summable_entropy.hasSum
  rw [mul_one] at hs
  have h₀ (n : ℕ) : 0 ≤ Real.log 10 * w n - w n * Real.log (w n) := by
    have h₃ := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 10)
    have h₄ := Real.log_nonpos (H.w_nonneg n) (H.weight_le_one n)
    nlinarith [H.w_nonneg n]
  refine h₁.trans ?_
  rw [xLaw, lintegral_sum_measure, ← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg h₀ hs.summable]
  exact tsum_congr h₂

/-- **The block law has finite entropy** relative to the product of its marginals. -/
theorem klDiv_law_ne_top (H : B.IsLeak w ε) :
    klDiv (B.law w ε) (((B.xLaw w).prod B.vLaw).prod (B.yLaw w ε)) ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (B.klDiv_law_le H)

/-- If the index can change between all copies of positive weight, the block law charges all
that the product of its marginals charges. -/
theorem prod_ac_law (H : B.IsLeak w ε)
    (hε : ∀ n k, n ≠ k → 0 < w n → 0 < w k → 0 < ε n k) :
    ((B.xLaw w).prod B.vLaw).prod (B.yLaw w ε) ≪ B.law w ε := by
  obtain ⟨_, _, _⟩ := B.isProbabilityMeasure_laws H
  rw [prod_eq_sum, law_eq_sum]
  refine Measure.absolutelyContinuous_sum_left fun n ↦ Measure.absolutelyContinuous_sum_right n ?_
  rcases (H.w_nonneg n).eq_or_lt with hn | hn
  · simp [← hn, Measure.AbsolutelyContinuous.rfl]
  refine .smul_left (.trans ?_ (Measure.absolutelyContinuous_smul (by simpa using hn))) _
  have h₁ : (B.startLaw n).prod (B.yLaw w ε) ≪ (B.startLaw n).prod (landingMix w) :=
    Measure.AbsolutelyContinuous.rfl.prod (B.yLaw_ac_landingMix H)
  refine h₁.trans ?_
  rw [landingMix, Measure.prod_sum_right]
  refine Measure.absolutelyContinuous_sum_left fun k ↦ ?_
  rw [Measure.prod_smul_right]
  rcases (H.w_nonneg k).eq_or_lt with hk | hk
  · simp [← hk, Measure.AbsolutelyContinuous.zero]
  refine Measure.smul_absolutelyContinuous.trans ?_
  rcases eq_or_ne n k with rfl | hnk
  · exact (Measure.absolutelyContinuous_smul (by simp)).trans
      (Measure.absolutelyContinuous_of_le (B.smul_prod_le_copyLaw H n))
  · refine (Measure.absolutelyContinuous_smul (c := ENNReal.ofReal (ε n k))
      (by simpa using hε n k hnk hn hk)).trans (Measure.absolutelyContinuous_of_le ?_)
    exact (Measure.le_sum (fun k ↦ ENNReal.ofReal (ε n k) • (B.startLaw n).prod (landing k))
      k).trans (Measure.le_add_left le_rfl)

end Block

end MathFinLib.SpxVix
