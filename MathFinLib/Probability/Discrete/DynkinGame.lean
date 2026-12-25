/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib.Probability.Discrete.SnellEnvelope
public import Mathlib.Probability.Process.HittingTime

/-!
# The Dynkin game of two adapted payoffs

Two players choose stopping times `τ` and `σ` bounded by `N`. The first one stops the game: it pays
`X_τ` when `τ ≤ σ` and `Y_σ` when `σ < τ`. The first player, who chooses `τ`, receives the payment
and the second, who chooses `σ`, pays it. With `X ≤ Y` before `N` the game has a value: the process
`V` with `V_N = X_N` and `V_i = max (X_i) (min (Y_i) (E[V_{i+1} | 𝓕_i]))`, and each player has an
optimal stopping time.

When the second player's payoff never binds, `V` is the Snell envelope of `X`.

## Main definitions

* `IsDynkinValue`: the recursion of the value of the game.
* `dynkinValue`: the process which solves it.
* `dynkinPayoff`: the payment for a pair of stopping times.

## Main results

* `isDynkinValue_dynkinValue`: the recursion has a solution.
* `IsDynkinValue.integral_le_payoff`, `IsDynkinValue.integral_payoff_le`: a stopping time at which
  the value meets `X`, with `V` a submartingale step before it, secures the value for the first
  player, and the same with `Y` for the second.
* `IsDynkinValue.exists_saddle`: the game has a saddle point, with the value `E V_0`.
* `isDynkinValue_snellEnvelope`: the Snell envelope is the value when `Y` is at least the envelope.

## References

* [Y. Kifer, *Dynkin's games and Israeli options*][Kifer2013]

## Tags

Dynkin game, game option, optimal stopping, saddle point, Snell envelope, MSC 60G40, MSC 91A15,
MSC 91G20, JEL G13
-/

@[expose] public section

namespace MathFinLib

open MeasureTheory ProbabilityTheory Set Finset

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {𝓕 : Filtration ℕ ‹MeasurableSpace Ω›} {X Y V : ℕ → Ω → ℝ} {N : ℕ}

/-- `V` solves the recursion of the Dynkin game of `X` and `Y` with the horizon `N`: it is `X` at
`N`, and `max X (min Y (E[V_{i+1} | 𝓕_i]))` before. -/
structure IsDynkinValue (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y V : ℕ → Ω → ℝ) (N : ℕ) : Prop where
  /-- The value is adapted. -/
  adapted : Adapted 𝓕 V
  /-- The value is integrable at each date. -/
  integrable : ∀ i, Integrable (V i) P
  /-- At the horizon the value is the payoff of the first player. -/
  terminal : V N = X N
  /-- Before the horizon, the recursion. -/
  recursion : ∀ i < N, V i =ᵐ[P] fun ω ↦ max (X i ω) (min (Y i ω) (P[V (i + 1) | 𝓕 i] ω))

/-- The recursion with `n` steps left, from the date `i`. -/
noncomputable def dynkinValueAux (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → ℝ) : ℕ → ℕ → Ω → ℝ
  | 0, i => X i
  | n + 1, i => fun ω ↦ max (X i ω) (min (Y i ω) (P[dynkinValueAux P 𝓕 X Y n (i + 1) | 𝓕 i] ω))

/-- **The value of the Dynkin game** of `X` and `Y` with the horizon `N`, frozen at `X N` after
it. -/
noncomputable def dynkinValue (P : Measure Ω) (𝓕 : Filtration ℕ ‹MeasurableSpace Ω›)
    (X Y : ℕ → Ω → ℝ) (N i : ℕ) : Ω → ℝ :=
  dynkinValueAux P 𝓕 X Y (N - i) (min i N)

private theorem measurable_dynkinValueAux (hX : Adapted 𝓕 X) (hY : Adapted 𝓕 Y) (n i : ℕ) :
    Measurable[𝓕 i] (dynkinValueAux P 𝓕 X Y n i) := by
  cases n with
  | zero => exact hX i
  | succ n => exact (hX i).max ((hY i).min stronglyMeasurable_condExp.measurable)

private theorem integrable_dynkinValueAux (hX : ∀ i, Integrable (X i) P)
    (hY : ∀ i, Integrable (Y i) P) (n i : ℕ) : Integrable (dynkinValueAux P 𝓕 X Y n i) P := by
  cases n with
  | zero => exact hX i
  | succ n => exact (hX i).sup ((hY i).inf integrable_condExp)

theorem isDynkinValue_dynkinValue (hX : Adapted 𝓕 X) (hY : Adapted 𝓕 Y)
    (hXi : ∀ i, Integrable (X i) P) (hYi : ∀ i, Integrable (Y i) P) (N : ℕ) :
    IsDynkinValue P 𝓕 X Y (dynkinValue P 𝓕 X Y N) N where
  adapted i := (measurable_dynkinValueAux hX hY (N - i) (min i N)).mono
    (𝓕.mono (min_le_left _ _)) le_rfl
  integrable i := integrable_dynkinValueAux hXi hYi _ _
  terminal := by
    simp only [dynkinValue, Nat.sub_self, min_self, dynkinValueAux]
  recursion i hi := by
    have hn : N - i = (N - (i + 1)) + 1 := by omega
    have h : dynkinValue P 𝓕 X Y N (i + 1) = dynkinValueAux P 𝓕 X Y (N - (i + 1)) (i + 1) := by
      rw [dynkinValue, min_eq_left (Nat.succ_le_of_lt hi)]
    rw [dynkinValue, min_eq_left hi.le, hn, h]
    exact .rfl

/-- **The payment of the game** when the first player stops at `τ` and the second at `σ`. -/
def dynkinPayoff (X Y : ℕ → Ω → ℝ) (τ σ : Ω → ℕ) (ω : Ω) : ℝ :=
  if τ ω ≤ σ ω then X (τ ω) ω else Y (σ ω) ω

private theorem integrable_dynkinPayoff (hX : ∀ i, Integrable (X i) P)
    (hY : ∀ i, Integrable (Y i) P) (hXa : Adapted 𝓕 X) (hYa : Adapted 𝓕 Y) {τ σ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ))
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) (hτN : ∀ ω, τ ω ≤ N)
    (hσN : ∀ ω, σ ω ≤ N) : Integrable (dynkinPayoff X Y τ σ) P := by
  have hm {ρ : Ω → ℕ} (hρ : IsStoppingTime 𝓕 fun ω ↦ (ρ ω : WithTop ℕ)) : Measurable ρ := by
    refine measurable_to_countable' fun n ↦ 𝓕.le n _ ?_
    have e : ρ ⁻¹' {n} = {ω | (ρ ω : WithTop ℕ) = (n : WithTop ℕ)} :=
      Set.ext fun ω ↦ WithTop.coe_eq_coe.symm
    rw [e]
    exact hρ.measurableSet_eq_of_countable n
  have hstop {Z : ℕ → Ω → ℝ} (hZ : ∀ i, Integrable (Z i) P) {ρ : Ω → ℕ}
      (hρ : IsStoppingTime 𝓕 fun ω ↦ (ρ ω : WithTop ℕ)) (hρN : ∀ ω, ρ ω ≤ N) :
      Integrable (fun ω ↦ Z (ρ ω) ω) P := by
    have hb : ∀ ω, (ρ ω : WithTop ℕ) ≤ (N : WithTop ℕ) := fun ω ↦ by exact_mod_cast hρN ω
    convert! integrable_stoppedValue ℕ hρ hZ hb using 1
  have hset : MeasurableSet {ω | τ ω ≤ σ ω} := measurableSet_le (hm hτ) (hm hσ)
  have h := Integrable.piecewise hset.nullMeasurableSet (hstop hX hτ hτN).integrableOn
    (hstop hY hσ hσN).integrableOn
  refine h.congr (.of_forall fun ω ↦ ?_)
  by_cases hle : τ ω ≤ σ ω
  · rw [dynkinPayoff, ite_eq_left hle,
      Set.piecewise_eq_of_mem _ _ _ (show ω ∈ {ω | τ ω ≤ σ ω} from hle)]
  · rw [dynkinPayoff, ite_eq_right hle,
      Set.piecewise_eq_of_notMem _ _ _ (show ω ∉ {ω | τ ω ≤ σ ω} from hle)]

/-- The mean of an integrable adapted process at a bounded stopping time is at most its initial
mean, when each step before the stopping time is a supermartingale step. -/
private theorem integral_stopped_le_of_condExp_le [IsFiniteMeasure P] {U : ℕ → Ω → ℝ}
    (hU : Adapted 𝓕 U) (hUi : ∀ i, Integrable (U i) P) {κ : Ω → ℕ}
    (hκ : IsStoppingTime 𝓕 fun ω ↦ (κ ω : WithTop ℕ)) (hκN : ∀ ω, κ ω ≤ N)
    (h : ∀ i < N, ∀ᵐ ω ∂P, i < κ ω → P[U (i + 1) | 𝓕 i] ω ≤ U i ω) :
    ∫ ω, U (κ ω) ω ∂P ≤ ∫ ω, U 0 ω ∂P := by
  have hset (i : ℕ) : MeasurableSet[𝓕 i] {ω | i < κ ω} := by
    have h1 := (hκ i).compl
    have e : {ω | i < κ ω} = {ω | (κ ω : WithTop ℕ) ≤ i}ᶜ := by
      ext ω
      simp [not_le]
    rw [e]
    exact h1
  have hstep (i : ℕ) : Integrable ({ω | i < κ ω}.indicator fun ω ↦ U (i + 1) ω - U i ω) P :=
    ((hUi (i + 1)).sub (hUi i)).indicator (𝓕.le i _ (hset i))
  have hsum (ω : Ω) : U (κ ω) ω = U 0 ω
      + ∑ i ∈ range N, {ω | i < κ ω}.indicator (fun ω ↦ U (i + 1) ω - U i ω) ω := by
    have e : (range N).filter (fun i ↦ i < κ ω) = range (κ ω) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.trans_le (hκN ω), h⟩⟩
    simp only [indicator_apply, mem_setOf_eq]
    rw [← sum_filter, e, sum_range_sub (fun i ↦ U i ω)]
    ring
  simp only [hsum]
  rw [integral_add (hUi 0) (integrable_finsetSum _ fun i _ ↦ hstep i),
    integral_finsetSum _ fun i _ ↦ hstep i]
  refine add_le_of_nonpos_right (sum_nonpos fun i hi ↦ ?_)
  rw [integral_indicator (𝓕.le i _ (hset i)), integral_sub (hUi (i + 1)).integrableOn
    (hUi i).integrableOn, ← setIntegral_condExp (𝓕.le i) (hUi (i + 1)) (hset i), sub_nonpos]
  refine setIntegral_mono_on_ae integrable_condExp.integrableOn (hUi i).integrableOn
    (𝓕.le i _ (hset i)) ?_
  exact h i (Finset.mem_range.1 hi)

private theorem isStoppingTime_min {τ σ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ))
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) :
    IsStoppingTime 𝓕 fun ω ↦ ((min (τ ω) (σ ω) : ℕ) : WithTop ℕ) :=
  hτ.min hσ

namespace IsDynkinValue

variable [IsFiniteMeasure P] (h : IsDynkinValue P 𝓕 X Y V N)
  (hX : Adapted 𝓕 X) (hY : Adapted 𝓕 Y) (hXi : ∀ i, Integrable (X i) P)
  (hYi : ∀ i, Integrable (Y i) P) (hXY : ∀ i < N, ∀ ω, X i ω ≤ Y i ω)

include h in
omit [IsFiniteMeasure P] in
private theorem ae_le_value : ∀ᵐ ω ∂P, ∀ i ≤ N, X i ω ≤ V i ω := by
  refine ae_all_iff.2 fun i ↦ ?_
  rcases lt_trichotomy i N with hi | rfl | hi
  · filter_upwards [h.recursion i hi] with ω hω _
    rw [hω]
    exact le_max_left _ _
  · exact ae_of_all _ fun ω _ ↦ (congrFun h.terminal ω).ge
  · exact ae_of_all _ fun ω h' ↦ absurd h' hi.not_ge

include h hXY in
omit [IsFiniteMeasure P] in
private theorem ae_value_le : ∀ᵐ ω ∂P, ∀ i < N, V i ω ≤ Y i ω := by
  refine ae_all_iff.2 fun i ↦ ?_
  by_cases hi : i < N
  · filter_upwards [h.recursion i hi] with ω hω _
    rw [hω]
    exact max_le (hXY i hi ω) (min_le_left _ _)
  · exact ae_of_all _ fun ω h' ↦ absurd h' hi

include h hX hY hXi hYi hXY in
/-- **The first player secures the value** with a stopping time `τ` at which the value is at most
`X`, and before which the value is a submartingale step. -/
theorem integral_le_payoff {τ σ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ))
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) (hτN : ∀ ω, τ ω ≤ N) (hσN : ∀ ω, σ ω ≤ N)
    (hbefore : ∀ i < N, ∀ᵐ ω ∂P, i < τ ω → V i ω ≤ P[V (i + 1) | 𝓕 i] ω)
    (hat : ∀ᵐ ω ∂P, V (τ ω) ω ≤ X (τ ω) ω) :
    ∫ ω, V 0 ω ∂P ≤ ∫ ω, dynkinPayoff X Y τ σ ω ∂P := by
  set κ : Ω → ℕ := fun ω ↦ min (τ ω) (σ ω) with hκ
  have hκs := isStoppingTime_min hτ hσ
  have hκN (ω : Ω) : κ ω ≤ N := (min_le_left _ _).trans (hτN ω)
  have h1 : ∫ ω, -V (κ ω) ω ∂P ≤ ∫ ω, -V 0 ω ∂P := by
    refine integral_stopped_le_of_condExp_le (U := fun i ω ↦ -V i ω) (fun i ↦ (h.adapted i).neg)
      (fun i ↦ (h.integrable i).neg) hκs hκN fun i hi ↦ ?_
    filter_upwards [hbefore i hi, condExp_neg (V (i + 1)) (𝓕 i) (μ := P)] with ω h2 h3 hlt
    change P[-V (i + 1) | 𝓕 i] ω ≤ -V i ω
    rw [h3, Pi.neg_apply, neg_le_neg_iff]
    exact h2 (hlt.trans_le (min_le_left _ _))
  rw [integral_neg, integral_neg, neg_le_neg_iff] at h1
  have hiV : Integrable (fun ω ↦ V (κ ω) ω) P := by
    have hb : ∀ ω, (κ ω : WithTop ℕ) ≤ (N : WithTop ℕ) := fun ω ↦ by exact_mod_cast hκN ω
    convert! integrable_stoppedValue ℕ hκs h.integrable hb using 1
  refine h1.trans (integral_mono_ae hiV
    (integrable_dynkinPayoff hXi hYi hX hY hτ hσ hτN hσN) ?_)
  filter_upwards [hat, h.ae_value_le hXY] with ω h2 h3
  unfold dynkinPayoff
  split_ifs with hle
  · rw [hκ]
    simpa only [min_eq_left hle] using h2
  · have hlt := not_le.1 hle
    rw [hκ]
    simpa only [min_eq_right hlt.le] using h3 (σ ω) (hlt.trans_le (hτN ω))

include h hX hY hXi hYi in
/-- **The second player pays at most the value** with a stopping time `σ` before which the value is
a supermartingale step, and at which, if it is before the horizon, `Y` is at most the value. -/
theorem integral_payoff_le {τ σ : Ω → ℕ}
    (hτ : IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ))
    (hσ : IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) (hτN : ∀ ω, τ ω ≤ N) (hσN : ∀ ω, σ ω ≤ N)
    (hbefore : ∀ i < N, ∀ᵐ ω ∂P, i < σ ω → P[V (i + 1) | 𝓕 i] ω ≤ V i ω)
    (hat : ∀ᵐ ω ∂P, σ ω < N → Y (σ ω) ω ≤ V (σ ω) ω) :
    ∫ ω, dynkinPayoff X Y τ σ ω ∂P ≤ ∫ ω, V 0 ω ∂P := by
  set κ : Ω → ℕ := fun ω ↦ min (τ ω) (σ ω) with hκ
  have hκs := isStoppingTime_min hτ hσ
  have hκN (ω : Ω) : κ ω ≤ N := (min_le_left _ _).trans (hτN ω)
  have h1 : ∫ ω, V (κ ω) ω ∂P ≤ ∫ ω, V 0 ω ∂P := by
    refine integral_stopped_le_of_condExp_le h.adapted h.integrable hκs hκN fun i hi ↦ ?_
    filter_upwards [hbefore i hi] with ω h2 hlt
    exact h2 (hlt.trans_le (min_le_right _ _))
  have hiV : Integrable (fun ω ↦ V (κ ω) ω) P := by
    have hb : ∀ ω, (κ ω : WithTop ℕ) ≤ (N : WithTop ℕ) := fun ω ↦ by exact_mod_cast hκN ω
    convert! integrable_stoppedValue ℕ hκs h.integrable hb using 1
  refine (integral_mono_ae (integrable_dynkinPayoff hXi hYi hX hY hτ hσ hτN hσN) hiV ?_).trans h1
  filter_upwards [hat, h.ae_le_value] with ω h2 h3
  unfold dynkinPayoff
  split_ifs with hle
  · rw [hκ]
    simpa only [min_eq_left hle] using h3 (τ ω) (hτN ω)
  · have hlt := not_le.1 hle
    rw [hκ]
    simpa only [min_eq_right hlt.le] using h2 (hlt.trans_le (hτN ω))

include h hX hY hXi hYi hXY in
/-- **The Dynkin game has a saddle point and the value `E V_0`**: with `X ≤ Y` before the horizon
there are stopping times `τ'` and `σ'` bounded by `N` such that `τ'` earns at least `E V_0`
against every stopping time of the second player, and `σ'` pays at most `E V_0` against every
stopping time of the first. `τ'` is the first date at which the value is at most `X`, and `σ'` the
first at which `Y` is at most the value, or `N`. -/
theorem exists_saddle :
    ∃ τ' σ' : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (τ' ω : WithTop ℕ)) ∧
      (IsStoppingTime 𝓕 fun ω ↦ (σ' ω : WithTop ℕ)) ∧ (∀ ω, τ' ω ≤ N) ∧ (∀ ω, σ' ω ≤ N) ∧
      (∀ σ : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (σ ω : WithTop ℕ)) → (∀ ω, σ ω ≤ N) →
        ∫ ω, V 0 ω ∂P ≤ ∫ ω, dynkinPayoff X Y τ' σ ω ∂P) ∧
      ∀ τ : Ω → ℕ, (IsStoppingTime 𝓕 fun ω ↦ (τ ω : WithTop ℕ)) → (∀ ω, τ ω ≤ N) →
        ∫ ω, dynkinPayoff X Y τ σ' ω ∂P ≤ ∫ ω, V 0 ω ∂P := by
  set g : ℕ → Ω → ℝ := fun i ω ↦ V i ω - X i ω with hg
  set k : ℕ → Ω → ℝ := fun i ω ↦ Y i ω - V i ω with hk
  have hgτ : IsStoppingTime 𝓕 fun ω ↦ ((hittingBtwn g (Iic 0) 0 N ω : ℕ) : WithTop ℕ) :=
    Adapted.isStoppingTime_hittingBtwn (fun i ↦ (h.adapted i).sub (hX i)) measurableSet_Iic
  have hkσ : IsStoppingTime 𝓕 fun ω ↦ ((hittingBtwn k (Iic 0) 0 N ω : ℕ) : WithTop ℕ) :=
    Adapted.isStoppingTime_hittingBtwn (fun i ↦ (hY i).sub (h.adapted i)) measurableSet_Iic
  refine ⟨hittingBtwn g (Iic 0) 0 N, hittingBtwn k (Iic 0) 0 N, hgτ, hkσ,
    fun ω ↦ hittingBtwn_le ω, fun ω ↦ hittingBtwn_le ω,
    fun σ hσ hσN ↦ h.integral_le_payoff hX hY hXi hYi hXY hgτ hσ (fun ω ↦ hittingBtwn_le ω) hσN
      (fun i hi ↦ ?_) ?_,
    fun τ hτ hτN ↦ h.integral_payoff_le hX hY hXi hYi hτ hkσ hτN (fun ω ↦ hittingBtwn_le ω)
      (fun i hi ↦ ?_) ?_⟩
  · filter_upwards [h.recursion i hi] with ω h1 hlt
    have h2 : 0 < V i ω - X i ω := not_le.1 (notMem_of_lt_hittingBtwn hlt (Nat.zero_le i))
    rw [h1] at h2 ⊢
    have h3 := (lt_max_iff.1 (sub_pos.1 h2)).resolve_left (lt_irrefl _)
    rw [max_eq_right h3.le]
    exact min_le_right _ _
  · refine ae_of_all _ fun ω ↦ ?_
    have he : ∃ j ∈ Set.Icc 0 N, g j ω ∈ Set.Iic (0 : ℝ) :=
      ⟨N, ⟨Nat.zero_le N, le_rfl⟩, by simp [hg, h.terminal]⟩
    exact sub_nonpos.1 (hittingBtwn_mem_set (u := g) (s := Set.Iic 0) he)
  · filter_upwards [h.recursion i hi, h.ae_value_le hXY] with ω h1 h2 hlt
    have h3 : 0 < Y i ω - V i ω := not_le.1 (notMem_of_lt_hittingBtwn hlt (Nat.zero_le i))
    have h4 : V i ω < Y i ω := sub_pos.1 h3
    rw [h1] at h4 ⊢
    have h5 := (max_lt_iff.1 h4).2
    have h6 : P[V (i + 1) | 𝓕 i] ω < Y i ω :=
      (min_lt_iff.1 h5).resolve_left (lt_irrefl _)
    rw [min_eq_right h6.le]
    exact le_max_right _ _
  · refine ae_of_all _ fun ω hlt ↦ ?_
    obtain ⟨j, hj, hjm⟩ := (hittingBtwn_lt_iff N le_rfl).1 hlt
    exact sub_nonpos.1 (hittingBtwn_mem_set (u := k) (s := Iic 0)
      ⟨j, Set.Ico_subset_Icc_self hj, hjm⟩)

end IsDynkinValue

/-- **The Snell envelope is the value of the game** when the payoff of the second player is at
least the envelope before the horizon, so that stopping never helps the second player. -/
theorem isDynkinValue_snellEnvelope (hX : Adapted 𝓕 X) (hXi : ∀ i, Integrable (X i) P)
    (hY : ∀ i < N, ∀ᵐ ω ∂P, snellEnvelope P 𝓕 univ X N i ω ≤ Y i ω) :
    IsDynkinValue P 𝓕 X Y (snellEnvelope P 𝓕 univ X N) N where
  adapted i := (snellEnvelope_stronglyAdapted hX N i).measurable
  integrable := snellEnvelope_integrable hXi N
  terminal := snellEnvelope_after_horizon le_rfl
  recursion i hi := by
    have h1 := congrFun (snellEnvelope_succ_of_mem (P := P) (𝓕 := 𝓕) (Z := X) hi (mem_univ i))
    filter_upwards [hY i hi] with ω h2
    have h3 : P[snellEnvelope P 𝓕 univ X N (i + 1) | 𝓕 i] ω ≤ Y i ω :=
      (le_max_right _ _).trans ((h1 ω).ge.trans h2)
    rw [min_eq_right h3]
    exact h1 ω

end MathFinLib
