/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Analysis.CylinderEvents
public import MathFinLib.Probability.Analysis.IndepIsometryKernel
public import MathFinLib.Probability.Gaussian.GaussianShift
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.Integration

/-!
# Kyle's model with several auctions: definitions and the insider's value function

An insider knows the value `V` of an asset and trades in `N` auctions against noise traders. A
market maker sees the total order flow of each auction and sets the price. This file states the
model, the insider's strategies, the pricing rules and the equilibrium of Kyle (1985), and
proves the two facts about them on which both halves of Kyle's Theorem 2 rest. The theorem itself is
`KyleSequential.kyleSequentialEquilibrium` in `Markets/Microstructure/KyleSequential.lean`, where
the choices made in the definitions are discussed.

The auctions are numbered from `0`, by `n : Fin N`, and there are `N + 1` dates: `n.castSucc` is the
date before auction `n` and `n.succ` the date after it. The variables `X n` and `U n` are the orders
placed in auction `n`, which Kyle writes `Δx_n` and `Δu_n`; they are not the positions.

## Main definitions

* `KyleSequentialModel`: the value and the noise orders, normal and independent.
* `KyleSequential.price`: the prices at the `N + 1` dates.
* `KyleSequential.flowInfo`, `KyleSequential.insiderInfo`: what the market maker and the insider
  know. `KyleSequential.flowFiltration` is the first as a filtration.
* `KyleSequential.IsStrategy`: the insider's strategies.
* `KyleSequential.IsAffineInFlow`, `KyleSequential.IsLinearRule`, `KyleSequential.linearRule`:
  pricing rules that are affine in the order flow of the auction, or in the whole order flow so far.
* `IsKyleSequentialEquilibrium`: the sequential auction equilibrium.

## Main results

* `KyleSequential.IsAffineInFlow.exists_feedback`: orders may be prescribed as functions of the
  current price.
* `KyleSequentialModel.condExp_profit`: let `D` be the gap between value and price. When the price
  moves by `L k` times the order flow from date `n` on, and `α`, `δ` solve the backward equations,
  `α n D_n² + δ n` bounds the conditional expected profit from date `n` on, with equality for the
  orders `b k D_k`.
* `KyleSequentialModel.ae_value_flow_iff`: under every strategy the value and the order flow have,
  jointly, the null sets of Lebesgue measure.
* `KyleSequentialModel.price_step_transfer`: so a price move that is linear in the order flow almost
  surely under one strategy is so under all of them.

## References

* [A. S. Kyle, *Continuous Auctions and Insider Trading*][Kyle1985], for the model. The text of the
  paper was not available to us.

## Tags

Kyle model, sequential auctions, informed trading, dynamic programming, value function,
conditional expectation, MSC 91B26, JEL D82, JEL G14
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

/-- **Kyle's model with `N` auctions.** The value `V` is normal with mean `p₀` and variance `σ_v²`,
the noise trading `U n` in auction `n` is normal with mean `0` and variance `σ_u² Δt n`, and the
`N + 1` variables are independent. The noise orders are the increments of a Brownian motion with
variance rate `σ_u²` over intervals of lengths `Δt n`. The lengths are arbitrary positive numbers,
so the variances of the noise orders are arbitrary too. -/
structure KyleSequentialModel (μ : Measure Ω) (V : Ω → ℝ) (U : Fin N → Ω → ℝ) (p₀ σ_v σ_u : ℝ)
    (Δt : Fin N → ℝ) : Prop where
  σ_v_pos : 0 < σ_v
  σ_u_pos : 0 < σ_u
  Δt_pos (n : Fin N) : 0 < Δt n
  v_meas : Measurable V
  u_meas (n : Fin N) : Measurable (U n)
  v_gaussian : HasGaussianLaw V μ
  u_gaussian (n : Fin N) : HasGaussianLaw (U n) μ
  /-- The value and the noise orders are mutually independent. -/
  indep : iIndepFun (Fin.cons V U : Fin (N + 1) → Ω → ℝ) μ
  mean_v : ∫ ω, V ω ∂μ = p₀
  var_v : Var[V; μ] = σ_v ^ 2
  mean_u (n : Fin N) : ∫ ω, U n ω ∂μ = 0
  var_u (n : Fin N) : Var[U n; μ] = σ_u ^ 2 * Δt n

namespace KyleSequential

/-- The prices `p₀, p_1, …, p_N` at the `N + 1` dates when the market maker uses the pricing rule
`P` and the order flow is `Y`: the price of auction `n` is `P n` at the path of the order flow. -/
def price (p₀ : ℝ) (P : Fin N → (Fin N → ℝ) → ℝ) (Y : Fin N → Ω → ℝ) : Fin (N + 1) → Ω → ℝ :=
  Fin.cons (fun _ ↦ p₀) fun n ω ↦ P n fun k ↦ Y k ω

/-- What the market maker has seen at date `n`: the order flow of the auctions before `n`. -/
@[instance_reducible]
def flowInfo (Y : Fin N → Ω → ℝ) (n : Fin (N + 1)) : MeasurableSpace Ω :=
  (cylinderEvents {k : Fin N | k.castSucc < n}).comap fun ω k ↦ Y k ω

/-- What the insider knows when auction `n` opens: the value and the past prices `S`. For a
strategy this includes the insider's own past orders, which are functions of the same data. -/
@[instance_reducible]
def insiderInfo (V : Ω → ℝ) (S : Fin (N + 1) → Ω → ℝ) (n : Fin N) : MeasurableSpace Ω :=
  MeasurableSpace.comap V inferInstance ⊔
    (cylinderEvents (Set.Iio n)).comap fun ω (k : Fin N) ↦ S k.succ ω

/-- The profit of the orders `X` from auction `n` on, at the prices `S`: the sum of
`(V − p_k) x_k` over the auctions `k ≥ n`. -/
def profit (V : Ω → ℝ) (S : Fin (N + 1) → Ω → ℝ) (X : Fin N → Ω → ℝ) (n : Fin N) : Ω → ℝ :=
  fun ω ↦ ∑ k ∈ Ici n, (V ω - S k.succ ω) * X k ω

/-- **The insider's strategies** against the pricing rule `P`: the order `X n` depends on the value
and the past prices, and is square-integrable. Against a linear rule the prices are then
square-integrable too, and the profits are integrable. -/
def IsStrategy (μ : Measure Ω) (V : Ω → ℝ) (U : Fin N → Ω → ℝ) (p₀ : ℝ)
    (P : Fin N → (Fin N → ℝ) → ℝ) (X : Fin N → Ω → ℝ) : Prop :=
  ∀ n, Measurable[insiderInfo V (price p₀ P (X + U)) n] (X n) ∧ MemLp (X n) 2 μ

/-- The price of auction `n` is **affine in the order flow of that auction**, with a constant slope
`lam n`; on the order flow of the past it depends in an arbitrary Borel way. -/
def IsAffineInFlow (P : Fin N → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (lam : Fin N → ℝ) (g : ∀ n : Fin N, (Set.Iio n → ℝ) → ℝ), (∀ n, Measurable (g n)) ∧
    ∀ n y, P n y = g n (fun k ↦ y k) + lam n * y n

/-- **Kyle's linear pricing rules**: the price of auction `n` is an affine function of the order
flows up to `n`. -/
def IsLinearRule (P : Fin N → (Fin N → ℝ) → ℝ) : Prop :=
  ∃ (a : Fin N → ℝ) (C : Fin N → Fin N → ℝ), ∀ n y, P n y = a n + ∑ k ∈ Iic n, C n k * y k

/-- The linear rule with intercept `p₀` and slopes `lam`: the price of auction `n` is
`p₀ + ∑_{k ≤ n} lam k · y k`. -/
def linearRule (p₀ : ℝ) (lam : Fin N → ℝ) : Fin N → (Fin N → ℝ) → ℝ :=
  fun n y ↦ p₀ + ∑ k ∈ Iic n, lam k * y k

end KyleSequential

open KyleSequential

/-- **A sequential auction equilibrium** of Kyle's model (Kyle 1985): the pricing rule `P` and
the insider's strategy `X` are such that

* at every auction `n`, whatever other strategy the insider changes to from `n` on, the conditional
  expectation of the profit from `n` on, given what the insider knows at `n`, does not increase;
* the price of every auction is the conditional expectation of the value given the order flow up to
  and including that auction.

The conditional expectation of a profit that is not integrable is `0` by convention. The insider
gets as much by not trading from auction `n` on, so such strategies add nothing to the first
condition.

The definition is meant for rules whose price does not depend on later order flow, such as those of
`IsAffineInFlow`. For other `P` the information at auction `n` may differ between `X` and `X'`, and
a conditional expectation given a σ-algebra that is not below the ambient one is `0`. -/
structure IsKyleSequentialEquilibrium (μ : Measure Ω) (V : Ω → ℝ) (U : Fin N → Ω → ℝ) (p₀ : ℝ)
    (P : Fin N → (Fin N → ℝ) → ℝ) (X : Fin N → Ω → ℝ) : Prop where
  isStrategy : IsStrategy μ V U p₀ P X
  optimal (n : Fin N) (X' : Fin N → Ω → ℝ) : IsStrategy μ V U p₀ P X' → (∀ k < n, X' k = X k) →
    μ[profit V (price p₀ P (X' + U)) X' n | insiderInfo V (price p₀ P (X + U)) n]
      ≤ᵐ[μ] μ[profit V (price p₀ P (X + U)) X n | insiderInfo V (price p₀ P (X + U)) n]
  efficient (n : Fin N) : price p₀ P (X + U) n.succ =ᵐ[μ] μ[V | flowInfo (X + U) n.succ]

namespace KyleSequential

section Basic

variable {p₀ : ℝ} {P : Fin N → (Fin N → ℝ) → ℝ} {V : Ω → ℝ} {S : Fin (N + 1) → Ω → ℝ}
  {X X' Y Y' : Fin N → Ω → ℝ}

@[simp] lemma price_zero : price p₀ P Y 0 = fun _ ↦ p₀ := rfl

@[simp] lemma price_succ (n : Fin N) : price p₀ P Y n.succ = fun ω ↦ P n fun k ↦ Y k ω := rfl

/-- A linear rule is affine in the current order flow. -/
lemma IsLinearRule.isAffineInFlow (hP : IsLinearRule P) : IsAffineInFlow P := by
  obtain ⟨a, C, hC⟩ := hP
  refine ⟨fun n ↦ C n n, fun n z ↦ a n + ∑ k : Set.Iio n, C n k * z k, fun n ↦ by fun_prop,
    fun n y ↦ ?_⟩
  rw [hC, ← insert_Iio, sum_insert (by simp)]
  have : ∑ k ∈ Iio n, C n k * y k = ∑ k : Set.Iio n, C n k * y k := by
    rw [← Finset.sum_coe_sort (Iio n) fun k ↦ C n k * y k]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun k ↦ by simp) _ _ fun _ ↦ rfl
  rw [this]; ring

lemma isLinearRule_linearRule (p₀ : ℝ) (lam : Fin N → ℝ) : IsLinearRule (linearRule p₀ lam) :=
  ⟨fun _ ↦ p₀, fun _ ↦ lam, fun _ _ ↦ rfl⟩

/-- Under `linearRule p₀ lam` the price moves by `lam n` times the order flow in auction `n`. -/
lemma price_linearRule_succ {lam : Fin N → ℝ} (n : Fin N) :
    price p₀ (linearRule p₀ lam) Y n.succ
      = fun ω ↦ price p₀ (linearRule p₀ lam) Y n.castSucc ω + lam n * Y n ω := by
  have hs (j : Fin (N + 1)) (ω : Ω) : price p₀ (linearRule p₀ lam) Y j ω
      = p₀ + ∑ k with k.castSucc < j, lam k * Y k ω := by
    cases j using Fin.cases with
    | zero => simp
    | succ j =>
      exact congrArg _ (sum_congr (by ext k; simp [Fin.castSucc_lt_succ_iff]) fun _ _ ↦ rfl)
  funext ω
  rw [hs, hs]
  simp only [Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
  rw [filter_ge_eq_Iic, filter_gt_eq_Iio, ← add_sum_Iio_eq_sum_Iic]
  ring

/-- The price at date `n` only depends on the order flow of the auctions before `n`. -/
lemma IsAffineInFlow.price_congr (hP : IsAffineInFlow P) {n : Fin (N + 1)}
    (h : ∀ k : Fin N, k.castSucc < n → Y k = Y' k) : price p₀ P Y n = price p₀ P Y' n := by
  obtain ⟨lam, g, -, hg⟩ := hP
  cases n using Fin.cases with
  | zero => rfl
  | succ n =>
    funext ω
    simp only [price_succ, hg]
    rw [h n Fin.castSucc_lt_succ]
    congr 2
    funext k
    rw [h k (Fin.castSucc_lt_succ_iff.2 (le_of_lt k.2))]

/-- The price at date `n` is known to whoever knows the order flow before `n`. -/
lemma IsAffineInFlow.measurable_price (hP : IsAffineInFlow P) {m : MeasurableSpace Ω}
    {n : Fin (N + 1)} (h : ∀ k : Fin N, k.castSucc < n → Measurable[m] (Y k)) :
    Measurable[m] (price p₀ P Y n) := by
  obtain ⟨lam, g, hgm, hg⟩ := hP
  cases n using Fin.cases with
  | zero => exact measurable_const
  | succ n =>
    simp only [price_succ, hg]
    exact ((hgm n).comp (measurable_pi_iff.2 fun k ↦
      h k (Fin.castSucc_lt_succ_iff.2 (le_of_lt k.2)))).add
        ((h n Fin.castSucc_lt_succ).const_mul _)

lemma measurable_flowInfo {n : Fin (N + 1)} {k : Fin N} (hk : k.castSucc < n) :
    Measurable[flowInfo Y n] (Y k) :=
  (comap_measurable fun ω (j : Fin N) ↦ Y j ω).eval_cylinderEvents
    (Δ := {j : Fin N | j.castSucc < n}) (Set.mem_ofPred.2 hk)

lemma flowInfo_mono {i j : Fin (N + 1)} (hij : i ≤ j) : flowInfo Y i ≤ flowInfo Y j :=
  MeasurableSpace.comap_mono (cylinderEvents_mono fun _ hk ↦ lt_of_lt_of_le hk hij)

/-- **The market maker's filtration**: at date `n` the order flow of the auctions before `n`. -/
def flowFiltration (hY : ∀ k, Measurable (Y k)) : Filtration (Fin (N + 1)) mΩ where
  seq := flowInfo Y
  mono' _ _ hij := flowInfo_mono hij
  le' _ := (measurable_cylinderEvents_iff.2 fun k _ ↦ hY k).comap_le

lemma measurable_insiderInfo (n : Fin N) : Measurable[insiderInfo V S n] V :=
  (comap_measurable V).mono le_sup_left le_rfl

lemma measurable_price_succ_insiderInfo {k n : Fin N} (hk : k < n) :
    Measurable[insiderInfo V S n] (S k.succ) :=
  ((comap_measurable fun ω (k : Fin N) ↦ S k.succ ω).eval_cylinderEvents (Δ := Set.Iio n) hk).mono
    le_sup_right le_rfl

/-- The insider knows the price at which auction `n` opens. -/
lemma measurable_price_insiderInfo (n : Fin N) :
    Measurable[insiderInfo V (price p₀ P Y) n] (price p₀ P Y n.castSucc) := by
  obtain h | ⟨k, hk⟩ := Fin.eq_zero_or_eq_succ n.castSucc
  · rw [h]; exact measurable_const
  · rw [hk]
    have hkn : k < n := by rw [← Fin.castSucc_lt_castSucc_iff, hk]; exact Fin.castSucc_lt_succ
    exact measurable_price_succ_insiderInfo hkn

/-- Strategies that agree before auction `n` lead to the same information at `n`. -/
lemma IsAffineInFlow.insiderInfo_congr (hP : IsAffineInFlow P) {U : Fin N → Ω → ℝ} {n : Fin N}
    (h : ∀ k < n, X' k = X k) : insiderInfo V (price p₀ P (X' + U)) n
      = insiderInfo V (price p₀ P (X + U)) n := by
  have key {X X' : Fin N → Ω → ℝ} (h : ∀ k < n, X' k = X k) :
      insiderInfo V (price p₀ P (X' + U)) n ≤ insiderInfo V (price p₀ P (X + U)) n := by
    refine sup_le (measurable_insiderInfo n).comap_le
      (measurable_cylinderEvents_iff.2 fun k (hk : k < n) ↦ ?_).comap_le
    have h1 : price p₀ P (X' + U) k.succ = price p₀ P (X + U) k.succ :=
      hP.price_congr fun j hj ↦ by
        rw [Pi.add_apply, Pi.add_apply, h j ((Fin.castSucc_lt_succ_iff.1 hj).trans_lt hk)]
    have h2 : Measurable[insiderInfo V (price p₀ P (X + U)) n] (price p₀ P (X + U) k.succ) :=
      measurable_price_succ_insiderInfo hk
    rw [← h1] at h2
    exact h2
  exact (key h).antisymm (key fun k hk ↦ (h k hk).symm)

/-- **Feedback strategies exist**: orders may be prescribed as functions of the current price. -/
lemma IsAffineInFlow.exists_feedback (hP : IsAffineInFlow P) (U : Fin N → Ω → ℝ)
    (φ : Fin N → (Ω → ℝ) → Ω → ℝ) :
    ∃ X : Fin N → Ω → ℝ, ∀ k, X k = φ k (price p₀ P (X + U) k.castSucc) := by
  suffices ∀ n : Fin (N + 1), ∃ X : Fin N → Ω → ℝ, ∀ k : Fin N, k.castSucc < n →
      X k = φ k (price p₀ P (X + U) k.castSucc) by
    obtain ⟨X, hX⟩ := this (Fin.last N)
    exact ⟨X, fun k ↦ hX k (Fin.castSucc_lt_last k)⟩
  intro n
  induction n using Fin.induction with
  | zero => exact ⟨0, fun k hk ↦ absurd hk (Fin.not_lt_zero _)⟩
  | succ n ih =>
    obtain ⟨X, hX⟩ := ih
    refine ⟨Function.update X n (φ n (price p₀ P (X + U) n.castSucc)), fun k hk ↦ ?_⟩
    have hk' : k ≤ n := Fin.castSucc_lt_succ_iff.1 hk
    have hprice : price p₀ P (Function.update X n (φ n (price p₀ P (X + U) n.castSucc)) + U)
        k.castSucc = price p₀ P (X + U) k.castSucc := hP.price_congr fun j hj ↦ by
      have : j ≠ n := ((Fin.castSucc_lt_castSucc_iff.1 hj).trans_le hk').ne
      rw [Pi.add_apply, Pi.add_apply, Function.update_of_ne this]
    rw [hprice]
    rcases hk'.eq_or_lt with rfl | hlt
    · rw [Function.update_self]
    · rw [Function.update_of_ne hlt.ne, ← hX k (Fin.castSucc_lt_castSucc_iff.2 hlt)]

end Basic

section Model

variable {μ : Measure Ω} {V : Ω → ℝ} {U X : Fin N → Ω → ℝ} {p₀ σ_v σ_u : ℝ} {Δt : Fin N → ℝ}
  {P : Fin N → (Fin N → ℝ) → ℝ}

/-- The value and the noise orders of the auctions before date `n`. -/
@[instance_reducible]
def fullInfo (V : Ω → ℝ) (U : Fin N → Ω → ℝ) (n : Fin (N + 1)) : MeasurableSpace Ω :=
  (cylinderEvents (Set.Iic n)).comap fun ω i ↦ (Fin.cons V U : Fin (N + 1) → Ω → ℝ) i ω

lemma fullInfo_mono {m n : Fin (N + 1)} (hmn : m ≤ n) : fullInfo V U m ≤ fullInfo V U n :=
  MeasurableSpace.comap_mono (cylinderEvents_mono (Set.Iic_subset_Iic.2 hmn))

lemma measurable_value_fullInfo (n : Fin (N + 1)) : Measurable[fullInfo V U n] V :=
  (comap_measurable fun ω i ↦ (Fin.cons V U : Fin (N + 1) → Ω → ℝ) i ω).eval_cylinderEvents
    (i := 0) (Δ := Set.Iic n) (Fin.zero_le n)

lemma measurable_noise_fullInfo (n : Fin N) : Measurable[fullInfo V U n.succ] (U n) :=
  (comap_measurable fun ω i ↦ (Fin.cons V U : Fin (N + 1) → Ω → ℝ) i ω).eval_cylinderEvents
    (i := n.succ) (Δ := Set.Iic n.succ) Set.self_mem_Iic

private lemma insiderInfo_le_fullInfo_aux (hP : IsAffineInFlow P) {n : Fin N}
    (h : ∀ k < n, Measurable[fullInfo V U k.castSucc] (X k)) :
    insiderInfo V (price p₀ P (X + U)) n ≤ fullInfo V U n.castSucc := by
  have hle {k : Fin N} (hk : k < n) : k.succ ≤ n.castSucc := Fin.succ_le_castSucc_iff.2 hk
  have hX {k : Fin N} (hk : k < n) : Measurable[fullInfo V U n.castSucc] (X k) :=
    (h k hk).mono (fullInfo_mono (Fin.castSucc_le_castSucc_iff.2 hk.le)) le_rfl
  refine sup_le (measurable_value_fullInfo _).comap_le (measurable_cylinderEvents_iff.2 fun k hk ↦
    hP.measurable_price fun j hj ↦ ?_).comap_le
  have hj' : j < n := (Fin.castSucc_lt_succ_iff.1 hj).trans_lt hk
  exact (hX hj').add ((measurable_noise_fullInfo j).mono (fullInfo_mono (hle hj')) le_rfl)

/-- An order of a strategy only depends on the value and the earlier noise. -/
lemma measurable_fullInfo (hP : IsAffineInFlow P)
    (hX : ∀ n, Measurable[insiderInfo V (price p₀ P (X + U)) n] (X n)) (n : Fin N) :
    Measurable[fullInfo V U n.castSucc] (X n) := by
  induction n using WellFoundedLT.induction with
  | ind n ih => exact (hX n).mono (insiderInfo_le_fullInfo_aux hP ih) le_rfl

/-- What the insider knows is a function of the value and the past noise. -/
lemma IsStrategy.insiderInfo_le (hP : IsAffineInFlow P) (hX : IsStrategy μ V U p₀ P X)
    (n : Fin N) : insiderInfo V (price p₀ P (X + U)) n ≤ fullInfo V U n.castSucc :=
  insiderInfo_le_fullInfo_aux hP fun k _ ↦ measurable_fullInfo hP (fun n ↦ (hX n).1) k

lemma measurable_flow_fullInfo (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n))
    {k : Fin N} {n : Fin (N + 1)} (hk : k.castSucc < n) : Measurable[fullInfo V U n] ((X + U) k) :=
  have hk' : k.succ ≤ n := Fin.castSucc_lt_iff_succ_le.1 hk
  ((hX k).mono (fullInfo_mono hk.le) le_rfl).add
    ((measurable_noise_fullInfo k).mono (fullInfo_mono hk') le_rfl)

lemma flowInfo_le_fullInfo (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n))
    (n : Fin (N + 1)) : flowInfo (X + U) n ≤ fullInfo V U n :=
  (measurable_cylinderEvents_iff.2 fun _ hk ↦ measurable_flow_fullInfo hX hk).comap_le

lemma measurable_price_fullInfo (hP : IsAffineInFlow P)
    (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n)) (n : Fin (N + 1)) :
    Measurable[fullInfo V U n] (price p₀ P (X + U) n) :=
  hP.measurable_price fun _ hk ↦ measurable_flow_fullInfo hX hk

/-- The price path as a function of the order flow path. -/
lemma price_eq_coord (Y : Fin N → Ω → ℝ) (j : Fin (N + 1)) (ω : Ω) :
    price p₀ P Y j ω = price p₀ P (fun k (y : Fin N → ℝ) ↦ y k) j fun k ↦ Y k ω := by
  cases j using Fin.cases <;> rfl

lemma measurable_price_coord (hP : IsAffineInFlow P) (j : Fin (N + 1)) :
    Measurable (price p₀ P (fun k (y : Fin N → ℝ) ↦ y k) j) :=
  hP.measurable_price fun k _ ↦ measurable_pi_apply k

end Model

end KyleSequential

namespace KyleSequentialModel

open KyleSequential

variable {μ : Measure Ω} {V : Ω → ℝ} {U X : Fin N → Ω → ℝ} {p₀ σ_v σ_u : ℝ} {Δt : Fin N → ℝ}
  {P : Fin N → (Fin N → ℝ) → ℝ}

variable (h : KyleSequentialModel μ V U p₀ σ_v σ_u Δt)

include h

lemma isProbabilityMeasure : IsProbabilityMeasure μ := h.v_gaussian.isProbabilityMeasure

lemma measurable_cons (i : Fin (N + 1)) :
    Measurable ((Fin.cons V U : Fin (N + 1) → Ω → ℝ) i) := by
  cases i using Fin.cases with
  | zero => exact h.v_meas
  | succ i => exact h.u_meas i

lemma fullInfo_le (n : Fin (N + 1)) : fullInfo V U n ≤ mΩ :=
  (measurable_cylinderEvents_iff.2 fun i _ ↦ h.measurable_cons i).comap_le

omit mΩ h in
private lemma fullInfo_le_iSup (n : Fin N) : fullInfo V U n.castSucc ≤
    ⨆ i ∈ ({n.succ}ᶜ : Set (Fin (N + 1))),
      MeasurableSpace.comap ((Fin.cons V U : Fin (N + 1) → Ω → ℝ) i) inferInstance := by
  refine (measurable_cylinderEvents_iff.2 fun i (hi : i ≤ n.castSucc) ↦ ?_).comap_le
  have hin : i ∈ ({n.succ}ᶜ : Set (Fin (N + 1))) := (hi.trans_lt Fin.castSucc_lt_succ).ne
  exact Measurable.of_comap_le (le_iSup₂_of_le i hin le_rfl)

/-- The order flow of a strategy is measurable. -/
lemma measurable_flow (hP : IsAffineInFlow P) (hX : IsStrategy μ V U p₀ P X) (k : Fin N) :
    Measurable ((X + U) k) :=
  ((measurable_fullInfo hP (fun n ↦ (hX n).1) k).mono (h.fullInfo_le _) le_rfl).add (h.u_meas k)

/-- The noise of auction `n` is independent of the value and of the noise of all other auctions. -/
private lemma indep_noise (n : Fin N) {m : MeasurableSpace Ω}
    (hm : m ≤ ⨆ i ∈ ({n.succ}ᶜ : Set (Fin (N + 1))),
      MeasurableSpace.comap ((Fin.cons V U : Fin (N + 1) → Ω → ℝ) i) inferInstance) :
    Indep m (MeasurableSpace.comap (U n) inferInstance) μ := by
  have h1 := indep_iSup_of_disjoint (fun i ↦ (h.measurable_cons i).comap_le) h.indep
    (S := {n.succ}ᶜ) (T := {n.succ}) disjoint_compl_left
  rw [iSup_singleton (b := n.succ)] at h1
  exact indep_of_indep_of_le_left h1 hm

private lemma indep_fullInfo_noise (n : Fin N) :
    Indep (fullInfo V U n.castSucc) (MeasurableSpace.comap (U n) inferInstance) μ :=
  h.indep_noise n (fullInfo_le_iSup n)

lemma memLp_value : MemLp V 2 μ := h.v_gaussian.memLp_two

lemma memLp_noise (n : Fin N) : MemLp (U n) 2 μ := (h.u_gaussian n).memLp_two

lemma integral_noise_sq (n : Fin N) : ∫ ω, U n ω ^ 2 ∂μ = σ_u ^ 2 * Δt n := by
  rw [← h.var_u n, variance_of_integral_eq_zero (h.u_meas n).aemeasurable (h.mean_u n)]

lemma integral_sq_value_sub : ∫ ω, (V ω - p₀) ^ 2 ∂μ = σ_v ^ 2 := by
  rw [← h.var_v, variance_eq_integral h.v_meas.aemeasurable, h.mean_v]

/-- Anything known before auction `n` is uncorrelated with the noise of auction `n`. -/
lemma integral_mul_noise {n : Fin N} {f : Ω → ℝ}
    (hf : Measurable[fullInfo V U n.castSucc] f) : ∫ ω, f ω * U n ω ∂μ = 0 :=
  IndepFun.integral_mul_eq_zero (indep_of_indep_of_le_left (h.indep_fullInfo_noise n) hf.comap_le)
    (hf.mono (h.fullInfo_le _) le_rfl).aestronglyMeasurable
    (h.u_meas n).aestronglyMeasurable (h.mean_u n)

/-- The noise terms of one auction have conditional mean zero. -/
private lemma condExp_noise_terms {n : Fin N} {C : Ω → ℝ}
    (hC : Measurable[fullInfo V U n.castSucc] C) (hC2 : MemLp C 2 μ) (e : ℝ) :
    Integrable (fun ω ↦ C ω * U n ω + e * (U n ω ^ 2 - σ_u ^ 2 * Δt n)) μ ∧
      μ[fun ω ↦ C ω * U n ω + e * (U n ω ^ 2 - σ_u ^ 2 * Δt n) | fullInfo V U n.castSucc]
        =ᵐ[μ] 0 := by
  have := h.isProbabilityMeasure
  have hle := h.fullInfo_le n.castSucc
  have hU := h.memLp_noise n
  have hind := (h.indep_fullInfo_noise n).symm
  have i1 : Integrable (C * U n) μ := hC2.integrable_mul hU
  have i2 : Integrable (fun ω ↦ U n ω ^ 2 - σ_u ^ 2 * Δt n) μ :=
    hU.integrable_sq.sub (integrable_const _)
  refine ⟨i1.add (i2.const_mul e), ?_⟩
  have e1 : μ[U n | fullInfo V U n.castSucc] =ᵐ[μ] fun _ ↦ ∫ ω, U n ω ∂μ :=
    condExp_indep_eq (h.u_meas n).comap_le hle (comap_measurable _).stronglyMeasurable hind
  have e2 : μ[fun ω ↦ U n ω ^ 2 - σ_u ^ 2 * Δt n | fullInfo V U n.castSucc]
      =ᵐ[μ] fun _ ↦ ∫ ω, (U n ω ^ 2 - σ_u ^ 2 * Δt n) ∂μ :=
    condExp_indep_eq (h.u_meas n).comap_le hle
      (((comap_measurable (U n)).pow_const 2).sub_const _).stronglyMeasurable hind
  have e3 : ∫ ω, (U n ω ^ 2 - σ_u ^ 2 * Δt n) ∂μ = 0 := by
    rw [integral_sub hU.integrable_sq (integrable_const _), h.integral_noise_sq]; simp
  have e4 : μ[(C * U n) + e • (fun ω ↦ U n ω ^ 2 - σ_u ^ 2 * Δt n) | fullInfo V U n.castSucc]
      =ᵐ[μ] _ := condExp_add i1 (i2.smul e) _
  filter_upwards [e1, e2, e4, condExp_smul e (fun ω ↦ U n ω ^ 2 - σ_u ^ 2 * Δt n)
    (fullInfo V U n.castSucc) (μ := μ),
    condExp_mul_of_stronglyMeasurable_left hC.stronglyMeasurable i1 (hU.integrable one_le_two)]
    with ω h1 h2 h4 h5 h6
  refine h4.trans ?_
  rw [Pi.add_apply, h5, h6, Pi.smul_apply, Pi.mul_apply, h1, h2, h.mean_u, e3]
  simp

/-- **The insider's profit, completed to squares.** Suppose the gap `D` between value and price
follows `D_{k+1} = D_k − λ_k (x_k + u_k)` from date `n` on. If `α`, `δ` and `b` solve the backward
equations of the value function from `n` on, the profit from `n` on is `α_n D_n² + δ_n` minus a
weighted sum of the squares `(x_k − b_k D_k)²`, up to a term of conditional mean zero. -/
private lemma exists_profit_eq {D : Fin (N + 1) → Ω → ℝ} {α δ : Fin (N + 1) → ℝ}
    {L b : Fin N → ℝ} (hα : α (Fin.last N) = 0) (hδ : δ (Fin.last N) = 0)
    (hX : ∀ k, Measurable[fullInfo V U k.castSucc] (X k)) (hX2 : ∀ k, MemLp (X k) 2 μ)
    (hD : ∀ j, Measurable[fullInfo V U j] (D j)) {n : Fin (N + 1)} (hDn : MemLp (D n) 2 μ)
    (hs : ∀ k : Fin N, n ≤ k.castSucc → 0 < L k * (1 - α k.succ * L k) ∧
      α k.castSucc = 1 / (4 * L k * (1 - α k.succ * L k)) ∧
      b k = (1 - 2 * α k.succ * L k) / (2 * L k * (1 - α k.succ * L k)) ∧
      δ k.castSucc = δ k.succ + α k.succ * L k ^ 2 * σ_u ^ 2 * Δt k)
    (hrec : ∀ k : Fin N, n ≤ k.castSucc →
      D k.succ =ᵐ[μ] fun ω ↦ D k.castSucc ω - L k * (X k ω + U k ω)) :
    ∃ M : Ω → ℝ, Integrable M μ ∧ μ[M | fullInfo V U n] =ᵐ[μ] 0 ∧
      (∀ k : Fin N, n ≤ k.castSucc → MemLp (D k.castSucc) 2 μ) ∧
      (fun ω ↦ ∑ k with n ≤ k.castSucc, D k.succ ω * X k ω) =ᵐ[μ]
        fun ω ↦ α n * D n ω ^ 2 + δ n - ∑ k with n ≤ k.castSucc,
          L k * (1 - α k.succ * L k) * (X k ω - b k * D k.castSucc ω) ^ 2 + M ω := by
  have := h.isProbabilityMeasure
  induction n using Fin.reverseInduction with
  | last =>
    refine ⟨0, integrable_zero _ _ _, by rw [condExp_zero], fun k hk ↦
      absurd hk (Fin.castSucc_lt_last k).not_ge, .of_forall fun ω ↦ ?_⟩
    simp [hα, hδ]
  | cast n ih =>
    have hr := hrec n le_rfl
    have hsucc {k : Fin N} (hk : n.succ ≤ k.castSucc) : n.castSucc ≤ k.castSucc :=
      Fin.castSucc_lt_succ.le.trans hk
    have hD' : MemLp (D n.succ) 2 μ := (memLp_congr_ae hr).2
      (hDn.sub (((hX2 n).add (h.memLp_noise n)).const_mul (L n)))
    obtain ⟨M, iM, hM, hDk, hsum⟩ := ih hD' (fun k hk ↦ hs k (hsucc hk))
      fun k hk ↦ hrec k (hsucc hk)
    obtain ⟨hκ, e1, e2, e3⟩ := hs n le_rfl
    -- one auction, completed to a square: the profit of the order `x` and the value of the gap
    -- that it leaves
    have key (d s y x u : ℝ) :
        (y - L n * (x + u)) * x + (α n.succ * (y - L n * (x + u)) ^ 2 + d)
          = 1 / (4 * L n * (1 - α n.succ * L n)) * y ^ 2 + (d + α n.succ * L n ^ 2 * s)
            - L n * (1 - α n.succ * L n)
              * (x - (1 - 2 * α n.succ * L n) / (2 * L n * (1 - α n.succ * L n)) * y) ^ 2
            + ((-L n * x - 2 * α n.succ * L n * (y - L n * x)) * u
              + α n.succ * L n ^ 2 * (u ^ 2 - s)) := by
      have hL := left_ne_zero_of_mul hκ.ne'
      obtain ⟨r, hr⟩ : ∃ r, r = 1 - α n.succ * L n := ⟨_, rfl⟩
      have ha : α n.succ = (1 - r) / L n := by rw [hr]; field_simp; ring
      have h1 : 1 - 2 * α n.succ * L n = 2 * r - 1 := by rw [hr]; ring
      have hr0 : r ≠ 0 := hr ▸ right_ne_zero_of_mul hκ.ne'
      rw [h1, ← hr, ha]
      field_simp
      ring
    let C : Ω → ℝ := fun ω ↦
      -L n * X n ω - 2 * α n.succ * L n * (D n.castSucc ω - L n * X n ω)
    have hC : Measurable[fullInfo V U n.castSucc] C :=
      ((hX n).const_mul _).sub (((hD n.castSucc).sub ((hX n).const_mul _)).const_mul _)
    have hC2 : MemLp C 2 μ :=
      ((hX2 n).const_mul _).sub ((hDn.sub ((hX2 n).const_mul _)).const_mul _)
    obtain ⟨iN, hN⟩ := h.condExp_noise_terms hC hC2 (α n.succ * L n ^ 2)
    refine ⟨_, iN.add iM, ?_, fun k hk ↦ ?_, ?_⟩
    · refine (condExp_add iN iM _).trans ?_
      have h1 : μ[M | fullInfo V U n.castSucc] =ᵐ[μ] 0 := by
        refine (condExp_condExp_of_le (fullInfo_mono Fin.castSucc_lt_succ.le)
          (h.fullInfo_le n.succ)).symm.trans ((condExp_congr_ae hM).trans ?_)
        rw [condExp_zero]
      filter_upwards [hN, h1] with ω h2 h3
      rw [Pi.add_apply, h2, h3]; simp
    · rcases (Fin.castSucc_le_castSucc_iff.1 hk).eq_or_lt with rfl | hlt
      · exact hDn
      · exact hDk k (Fin.succ_le_castSucc_iff.2 hlt)
    · have hsplit (f : Fin N → ℝ) :
          ∑ k with n.castSucc ≤ k.castSucc, f k = f n + ∑ k with n.succ ≤ k.castSucc, f k := by
        simp only [Fin.castSucc_le_castSucc_iff, Fin.succ_le_castSucc_iff]
        rw [filter_le_eq_Ici, filter_lt_eq_Ioi, add_sum_Ioi_eq_sum_Ici]
      filter_upwards [hr, hsum] with ω h1 h2
      simp only [hsplit, h2, Pi.add_apply]
      rw [e1, e2, e3, mul_assoc (α n.succ * L n ^ 2)]
      have := key (δ n.succ) (σ_u ^ 2 * Δt n) (D n.castSucc ω) (X n ω) (U n ω)
      rw [← h1] at this
      simp only [C]
      linear_combination this

/-- The conditional expected profit from date `n` on is at most `α_n D_n² + δ_n`, with equality for
the orders `b_k D_k`. -/
lemma condExp_profit {D : Fin (N + 1) → Ω → ℝ} {α δ : Fin (N + 1) → ℝ}
    {L b : Fin N → ℝ} (hα : α (Fin.last N) = 0) (hδ : δ (Fin.last N) = 0)
    (hX : ∀ k, Measurable[fullInfo V U k.castSucc] (X k)) (hX2 : ∀ k, MemLp (X k) 2 μ)
    (hD : ∀ j, Measurable[fullInfo V U j] (D j)) {n : Fin (N + 1)} (hDn : MemLp (D n) 2 μ)
    (hs : ∀ k : Fin N, n ≤ k.castSucc → 0 < L k * (1 - α k.succ * L k) ∧
      α k.castSucc = 1 / (4 * L k * (1 - α k.succ * L k)) ∧
      b k = (1 - 2 * α k.succ * L k) / (2 * L k * (1 - α k.succ * L k)) ∧
      δ k.castSucc = δ k.succ + α k.succ * L k ^ 2 * σ_u ^ 2 * Δt k)
    (hrec : ∀ k : Fin N, n ≤ k.castSucc →
      D k.succ =ᵐ[μ] fun ω ↦ D k.castSucc ω - L k * (X k ω + U k ω)) :
    μ[fun ω ↦ ∑ k with n ≤ k.castSucc, D k.succ ω * X k ω | fullInfo V U n]
        ≤ᵐ[μ] (fun ω ↦ α n * D n ω ^ 2 + δ n) ∧
      ((∀ k : Fin N, n ≤ k.castSucc → X k =ᵐ[μ] fun ω ↦ b k * D k.castSucc ω) →
        μ[fun ω ↦ ∑ k with n ≤ k.castSucc, D k.succ ω * X k ω | fullInfo V U n]
          =ᵐ[μ] fun ω ↦ α n * D n ω ^ 2 + δ n) := by
  have := h.isProbabilityMeasure
  obtain ⟨M, iM, hM, hDk, hsum⟩ := h.exists_profit_eq hα hδ hX hX2 hD hDn hs hrec
  set A : Ω → ℝ := fun ω ↦ α n * D n ω ^ 2 + δ n
  set Q : Ω → ℝ := fun ω ↦ ∑ k with n ≤ k.castSucc,
    L k * (1 - α k.succ * L k) * (X k ω - b k * D k.castSucc ω) ^ 2 with hQ
  have iA : Integrable A μ := (hDn.integrable_sq.const_mul _).add (integrable_const _)
  have iQ : Integrable Q μ := integrable_finsetSum _ fun k hk ↦
    (((hX2 k).sub ((hDk k (mem_filter.1 hk).2).const_mul (b k))).integrable_sq).const_mul _
  have hAm : μ[A | fullInfo V U n] = A := condExp_of_stronglyMeasurable (h.fullInfo_le n)
    ((((hD n).pow_const 2).const_mul _).add_const _).stronglyMeasurable iA
  have key : μ[fun ω ↦ ∑ k with n ≤ k.castSucc, D k.succ ω * X k ω | fullInfo V U n]
      =ᵐ[μ] fun ω ↦ A ω - (μ[Q | fullInfo V U n]) ω := by
    refine (condExp_congr_ae hsum).trans ((condExp_add (iA.sub iQ) iM _).trans ?_)
    filter_upwards [condExp_sub iA iQ (fullInfo V U n), hM] with ω h1 h2
    rw [Pi.add_apply, h1, h2, Pi.sub_apply, hAm]; simp
  refine ⟨?_, fun hb ↦ ?_⟩
  · have hQ0 : 0 ≤ᵐ[μ] μ[Q | fullInfo V U n] := condExp_nonneg (.of_forall fun ω ↦
      sum_nonneg fun k hk ↦ mul_nonneg (hs k (mem_filter.1 hk).2).1.le (sq_nonneg _))
    filter_upwards [key, hQ0] with ω h1 h2
    rw [h1]; exact sub_le_self _ h2
  · have hQ0 : Q =ᵐ[μ] 0 := by
      have : ∀ᵐ ω ∂μ, ∀ k : Fin N, n ≤ k.castSucc → X k ω = b k * D k.castSucc ω :=
        ae_all_iff.2 fun k ↦ by
          by_cases hk : n ≤ k.castSucc
          · exact (hb k hk).mono fun ω h1 _ ↦ h1
          · exact .of_forall fun ω h1 ↦ absurd h1 hk
      filter_upwards [this] with ω h1
      refine sum_eq_zero fun k hk ↦ ?_
      rw [h1 k (mem_filter.1 hk).2]; simp
    filter_upwards [key, condExp_congr_ae (m := fullInfo V U n) hQ0] with ω h1 h2
    rw [h1, h2, condExp_zero]; simp

/-- **The noise hides the insider's orders from null sets**: whatever orders the insider places on
the information of the past, the value and the order flow have, jointly, the null sets of Lebesgue
measure. -/
lemma ae_value_flow_iff (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n))
    {B : Set (ℝ × (Fin N → ℝ))} (hB : MeasurableSet B) :
    (∀ᵐ ω ∂μ, (V ω, fun k ↦ (X + U) k ω) ∈ B) ↔ ∀ᵐ w, w ∈ B := by
  have := h.isProbabilityMeasure
  have hv (j : Fin N) : (σ_u ^ 2 * Δt j).toNNReal ≠ 0 :=
    (Real.toNNReal_pos.2 (mul_pos (pow_pos h.σ_u_pos 2) (h.Δt_pos j))).ne'
  have hUlaw (j : Fin N) : HasLaw (U j) (gaussianReal 0 (σ_u ^ 2 * Δt j).toNNReal) μ :=
    ⟨(h.u_meas j).aemeasurable, by
      rw [(h.u_gaussian j).map_eq_gaussianReal, h.mean_u, h.var_u]⟩
  -- without the insider's orders
  have hnoise : (∀ᵐ ω ∂μ, (V ω, fun k ↦ U k ω) ∈ B) ↔ ∀ᵐ w, w ∈ B := by
    have hUm : Measurable fun ω k ↦ U k ω := measurable_pi_iff.2 h.u_meas
    have hind : IndepFun V (fun ω k ↦ U k ω) μ := by
      have h1 := indep_iSup_of_disjoint (fun i ↦ (h.measurable_cons i).comap_le) h.indep
        (S := {(0 : Fin (N + 1))}) (T := {0}ᶜ) disjoint_compl_right
      rw [iSup_singleton (b := (0 : Fin (N + 1)))] at h1
      refine indep_of_indep_of_le_right h1 (Measurable.comap_le ?_)
      rw [@measurable_pi_iff]
      exact fun k ↦ Measurable.of_comap_le (le_iSup₂_of_le k.succ (by simp) le_rfl)
    have hU : μ.map (fun ω k ↦ U k ω)
        = Measure.pi fun k ↦ gaussianReal 0 (σ_u ^ 2 * Δt k).toNNReal := by
      rw [(iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (h.u_meas k).aemeasurable).1
        (h.indep.precomp (g := Fin.succ) (Fin.succ_injective N))]
      simp only [(hUlaw _).map_eq]
    have hσ : (σ_v ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (pow_pos h.σ_v_pos 2)).ne'
    refine (ae_map_iff (p := (· ∈ B)) (h.v_meas.prodMk hUm).aemeasurable hB).symm.trans ?_
    rw [hind.map_prod_eq_prod_map_map h.v_meas.aemeasurable hUm.aemeasurable, hU,
      h.v_gaussian.map_eq_gaussianReal, h.var_v, Measure.volume_eq_prod,
      Measure.ae_prod_iff_ae_ae (p := (· ∈ B)) hB, Measure.ae_prod_iff_ae_ae (p := (· ∈ B)) hB]
    refine (Filter.eventually_congr (.of_forall fun v ↦ ae_pi_gaussianReal_iff hv)).trans ?_
    exact ⟨fun h1 ↦ (gaussianReal_absolutelyContinuous' _ hσ).ae_le h1,
      fun h1 ↦ (gaussianReal_absolutelyContinuous _ hσ).ae_le h1⟩
  let Y : Fin (N + 1) → Fin N → Ω → ℝ := fun j k ↦ if k.castSucc < j then (X + U) k else U k
  suffices ∀ j, (∀ᵐ ω ∂μ, (V ω, fun k ↦ Y j k ω) ∈ B) ↔ ∀ᵐ ω ∂μ, (V ω, fun k ↦ U k ω) ∈ B by
    simpa only [Y, Fin.castSucc_lt_last, ite_true, hnoise] using this (Fin.last N)
  intro j
  induction j using Fin.induction with
  | zero => simp only [Y, Fin.not_lt_zero, ite_false]
  | succ j ih =>
    rw [← ih]
    let m : MeasurableSpace Ω := ⨆ i ∈ ({j.succ}ᶜ : Set (Fin (N + 1))),
      MeasurableSpace.comap ((Fin.cons V U : Fin (N + 1) → Ω → ℝ) i) inferInstance
    have hle : m ≤ mΩ := iSup₂_le fun i _ ↦ (h.measurable_cons i).comap_le
    have hfull : fullInfo V U j.castSucc ≤ m := fullInfo_le_iSup j
    have hUm {k : Fin N} (hk : k ≠ j) : Measurable[m] (U k) :=
      (comap_measurable (U k)).mono (le_iSup₂_of_le k.succ (by simpa using hk) le_rfl) le_rfl
    let Z : Ω → (ℝ × (Fin N → ℝ)) × ℝ :=
      fun ω ↦ ((V ω, fun k ↦ if k = j then 0 else Y j.castSucc k ω), X j ω)
    have hZ : Measurable[m] Z := by
      refine Measurable.prodMk (Measurable.prodMk
        ((measurable_value_fullInfo _).mono hfull le_rfl) (measurable_pi_iff.2 fun k ↦ ?_))
        ((hX j).mono hfull le_rfl)
      by_cases hk : k = j
      · simp only [hk, ite_true]; exact measurable_const
      · simp only [hk, ite_false, Y]
        split_ifs with hkj
        · exact (((hX k).mono (fullInfo_mono hkj.le) le_rfl).mono hfull le_rfl).add (hUm hk)
        · exact hUm hk
    have hind : IndepFun Z (U j) μ :=
      indep_of_indep_of_le_left (h.indep_noise j le_rfl) hZ.comap_le
    have hB' : MeasurableSet {w : ((ℝ × (Fin N → ℝ)) × ℝ) × ℝ |
        (w.1.1.1, Function.update w.1.1.2 j w.2) ∈ B} := by
      refine hB.preimage (Measurable.prodMk (by fun_prop) ?_)
      exact measurable_update'.comp (by fun_prop :
        Measurable fun w : ((ℝ × (Fin N → ℝ)) × ℝ) × ℝ ↦ (w.1.1.2, w.2))
    have key := ae_add_mem_iff_of_indepFun (hv j) (hZ.mono hle le_rfl).aemeasurable (hUlaw j) hind
      measurable_snd hB'
    have e1 (ω : Ω) : (fun k ↦ Y j.succ k ω)
        = Function.update (fun k ↦ if k = j then 0 else Y j.castSucc k ω) j (X j ω + U j ω) := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self]; simp [Y]
      · rw [Function.update_of_ne hk]
        simp only [Y, hk, ite_false, Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff,
          hk.le_iff_lt]
    have e2 (ω : Ω) : (fun k ↦ Y j.castSucc k ω)
        = Function.update (fun k ↦ if k = j then 0 else Y j.castSucc k ω) j (U j ω) := by
      funext k
      rcases eq_or_ne k j with rfl | hk
      · rw [Function.update_self]; simp [Y]
      · rw [Function.update_of_ne hk]; simp [hk]
    simp only [Set.mem_ofPred_eq, Z] at key
    simp only [e1]
    rw [key]
    simp only [← e2]

/-- Under every strategy the order flow has the null sets of Lebesgue measure. -/
lemma ae_flow_iff (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n)) {B : Set (Fin N → ℝ)}
    (hB : MeasurableSet B) : (∀ᵐ ω ∂μ, (fun k ↦ (X + U) k ω) ∈ B) ↔ ∀ᵐ y, y ∈ B := by
  refine (h.ae_value_flow_iff hX (measurable_snd hB)).trans ⟨fun h1 ↦ ?_, fun h1 ↦
    Measure.quasiMeasurePreserving_snd.ae h1⟩
  exact (Measure.ae_ae_of_ae_prod h1).exists.choose_spec

/-- If the price moves linearly with the order flow in auction `k` under one strategy, almost
surely, then it does so under all of them. -/
lemma price_step_transfer (hP : IsAffineInFlow P) {X' : Fin N → Ω → ℝ}
    (hX : ∀ n, Measurable[fullInfo V U n.castSucc] (X n))
    (hX' : ∀ n, Measurable[fullInfo V U n.castSucc] (X' n)) {k : Fin N} {l : ℝ}
    (hr : price p₀ P (X + U) k.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X + U) k.castSucc ω + l * (X k ω + U k ω)) :
    price p₀ P (X' + U) k.succ =ᵐ[μ]
      fun ω ↦ price p₀ P (X' + U) k.castSucc ω + l * (X' k ω + U k ω) := by
  let c : Fin N → (Fin N → ℝ) → ℝ := fun k y ↦ y k
  have hB : MeasurableSet {y : Fin N → ℝ |
      price p₀ P c k.succ y = price p₀ P c k.castSucc y + l * y k} :=
    measurableSet_eq_fun (measurable_price_coord hP _)
      ((measurable_price_coord hP _).add (by fun_prop : Measurable fun y : Fin N → ℝ ↦ l * y k))
  have key {Z : Fin N → Ω → ℝ} (hZ : ∀ n, Measurable[fullInfo V U n.castSucc] (Z n)) :
      (price p₀ P (Z + U) k.succ =ᵐ[μ]
        fun ω ↦ price p₀ P (Z + U) k.castSucc ω + l * (Z k ω + U k ω)) ↔
      ∀ᵐ y, price p₀ P c k.succ y = price p₀ P c k.castSucc y + l * y k := by
    refine Iff.trans (Filter.eventually_congr (.of_forall fun ω ↦ ?_)) (h.ae_flow_iff hZ hB)
    change price p₀ P (Z + U) k.succ ω = price p₀ P (Z + U) k.castSucc ω + l * _ ↔ _
    rw [price_eq_coord, price_eq_coord (Z + U) k.castSucc]
    rfl
  exact (key hX').2 ((key hX).1 hr)

end KyleSequentialModel

end MathFinLib
