/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import BrownianMotion.Auxiliary.Adapted
public import MathFinLib.Insurance.OptimalDividends.Model
public import MathFinLib.Pricing.Value
public import MathFinLib.Probability.Laws.ExponentialClock
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.Probability.StrongLaw

/-!
# Conditioning a dividend strategy on the first claim

A scenario is its first claim, followed by a scenario with the same law (`lintegral_law`). Before
the first claim a strategy pays along one fixed path (`Strategy.pre`), because no information comes
in. After a first claim that is survived it is an admissible strategy from the surplus left by that
claim (`Strategy.afterClaim`), and after a first claim that is ruin it pays nothing.

So the value splits at the first claim. Discounting at rate `c` up to the first claim, which arrives
at rate `λ`, is a clock of rate `c + λ` (`clock`). With `X_u = x + u p - ℓ_u` for the surplus before
the first claim, the value of a strategy that is worth `v` after the first claim is

`𝔼[a · ℓ_τ] + λ / (c + λ) 𝔼[∫_{α ≤ X_τ} v (X_τ - α) dF(α)]`, with `τ ∼ Exp(c + λ)`

(`Strategy.total`, `Strategy.value_eq`). With the optimal value function for `v` this is an upper
bound for every strategy (`Strategy.value_le_total`), one half of the dynamic programming principle
at the first claim.

The value of a strategy is also a contract value. Let the dividends earn the discount rate on an
account (`Strategy.account`). The contract that pays the balance at time `T` is worth the expected
discounted dividends up to `T`, and the least upper bound over `T` is the value of the strategy
(`Strategy.value_eq_iSup_account`). The measure is the law of the claims. The model has no traded
asset, so this is not a price by arbitrage.

## Main definitions

* `DividendModel.Strategy.pre`: the payments as long as no claim has arrived.
* `DividendModel.Strategy.surplus`: the surplus as long as no claim has arrived.
* `DividendModel.Strategy.afterClaim`: the strategy after a first claim that is survived.
* `DividendModel.Strategy.account`: the dividends up to a date, reinvested at the discount rate.

## Main results

* `DividendModel.lintegral_law`: integration over the scenarios, first after the first claim.
* `DividendModel.value_eq_iSup_lintegral`: the optimal value as the largest expected payoff along
  the claims of a Poisson process.
* `DividendModel.Strategy.value_le_total`: the bound for the value by conditioning on the first
  claim.
* `DividendModel.Strategy.value_eq`: the value, if it is known after the first claim.
* `DividendModel.value_eq_iSup_account`: the optimal value as the least upper bound of the values of
  contracts that pay the balance of a dividend account at a fixed date.
* `DividendModel.Strategy.value_le_ofReal`: the value is at most that of the initial surplus and all
  premiums. So the optimal value is finite (`DividendModel.value_lt_top`).

## References

* [P. Azcue and N. Muler, *A multidimensional problem of optimal dividends with irreversible
  switching: a convergent numerical scheme*][AzcueMuler2018], Section 2

## Tags

optimal dividends, dynamic programming, first claim, renewal argument, MSC 91G05, MSC 93E20,
JEL G22
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set Function
open MathFinLib.Contracts (Contract Payoff scenarioAt)
open scoped ENNReal NNReal

namespace MathFinLib

namespace DividendModel

variable {ι : Type*}

/-! ### The first claim and the scenario after it -/

/-- The scenario with first waiting time and claim `z`, followed by `ω`. -/
def cons (z : ℝ × (ι → ℝ)) (ω : Scenario ι) : Scenario ι
  | 0 => z
  | n + 1 => ω n

@[simp] lemma cons_zero (z : ℝ × (ι → ℝ)) (ω : Scenario ι) : cons z ω 0 = z := rfl

@[simp] lemma cons_succ (z : ℝ × (ι → ℝ)) (ω : Scenario ι) (n : ℕ) : cons z ω (n + 1) = ω n := rfl

lemma measurable_cons : Measurable fun q : (ℝ × (ι → ℝ)) × Scenario ι ↦ cons q.1 q.2 := by
  refine Measurable.of_eval fun n ↦ ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

@[simp] lemma claimTime_zero (ω : Scenario ι) : claimTime ω 0 = 0 := by simp [arrivalTime]

lemma claimTime_one (ω : Scenario ι) : claimTime ω 1 = (ω 0).1 := by simp [arrivalTime]

@[simp] lemma claimTime_cons_one (z : ℝ × (ι → ℝ)) (ω : Scenario ι) :
    claimTime (cons z ω) 1 = z.1 := claimTime_one _

lemma claimTime_cons_succ (z : ℝ × (ι → ℝ)) (ω : Scenario ι) (n : ℕ) :
    claimTime (cons z ω) (n + 1) = z.1 + claimTime ω n := by
  simp [arrivalTime, Finset.sum_range_succ', add_comm]

lemma isRegularScenario_cons {z : ℝ × (ι → ℝ)} {ω : Scenario ι} :
    IsRegularScenario (cons z ω) ↔ (0 < z.1 ∧ 0 ≤ z.2) ∧ IsRegularScenario ω :=
  ⟨fun h ↦ ⟨h 0, fun n ↦ h (n + 1)⟩, fun h n ↦ n.casesOn h.1 h.2⟩

namespace IsRegularScenario

variable {ω : Scenario ι}

lemma strictMono_claimTime (h : IsRegularScenario ω) : StrictMono (claimTime ω) :=
  strictMono_nat_of_lt_succ fun n ↦ by
    simpa [arrivalTime, Finset.sum_range_succ] using (h n).1

lemma claimTime_one_le (h : IsRegularScenario ω) (n : ℕ) : claimTime ω 1 ≤ claimTime ω (n + 1) :=
  h.strictMono_claimTime.monotone (by omega)

lemma claimTime_nonneg (h : IsRegularScenario ω) (n : ℕ) : 0 ≤ claimTime ω n := by
  simpa using h.strictMono_claimTime.monotone (Nat.zero_le n)

lemma claimTime_pos (h : IsRegularScenario ω) (n : ℕ) : 0 < claimTime ω (n + 1) := by
  simpa using h.strictMono_claimTime (Nat.succ_pos n)

end IsRegularScenario

/-! ### The law of the scenarios -/

/-- The first waiting time and claim are independent of the scenario after them, and that scenario
has the same law. -/
lemma map_cons_law (M : DividendModel ι) :
    (((expMeasure M.intensity).prod M.claimLaw).prod M.law).map (fun q ↦ cons q.1 q.2)
      = M.law := by
  classical
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range (N + 1) :=
    ⟨s.sup id, fun i hi ↦ Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩
  -- the factors outside `s` are replaced by the whole space
  set t' : ℕ → Set (ℝ × (ι → ℝ)) := fun i ↦ if i ∈ s then t i else univ with ht'
  have hmt' (i : ℕ) : MeasurableSet (t' i) := by
    simp only [ht']
    split_ifs
    exacts [ht i, .univ]
  have hset : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (N + 1) : Set ℕ) t' := by
    ext ω
    refine ⟨fun h i _ ↦ ?_, fun h i hi ↦ by simpa [ht', Finset.mem_coe.1 hi] using h i (hN hi)⟩
    simp only [ht']
    split_ifs with hi
    exacts [h i hi, mem_univ _]
  have hpre : (fun q : (ℝ × (ι → ℝ)) × Scenario ι ↦ cons q.1 q.2) ⁻¹'
      Set.pi (Finset.range (N + 1) : Set ℕ) t'
      = t' 0 ×ˢ Set.pi (Finset.range N : Set ℕ) fun i ↦ t' (i + 1) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_prod]
    exact ⟨fun h ↦ ⟨h 0 (Nat.succ_pos _), fun i hi ↦ h (i + 1) (by omega)⟩,
      fun h i ↦ i.casesOn (fun _ ↦ h.1) fun i hi ↦ h.2 i (by omega)⟩
  rw [hset, Measure.map_apply measurable_cons
    (MeasurableSet.pi (Finset.countable_toSet _) fun i _ ↦ hmt' i), hpre, Measure.prod_prod, law,
    Measure.infinitePi_pi _ fun i _ ↦ hmt' _, mul_comm,
    ← Finset.prod_range_succ' fun i ↦ (expMeasure M.intensity).prod M.claimLaw (t' i)]
  refine (Finset.prod_subset hN fun i _ hi ↦ by simp [ht', hi]).symm.trans
    (Finset.prod_congr rfl fun i hi ↦ by simp [ht', hi])

lemma ae_firstClaim (M : DividendModel ι) :
    ∀ᵐ z ∂(expMeasure M.intensity).prod M.claimLaw, 0 < z.1 ∧ 0 ≤ z.2 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_expMeasure_pos M.intensity_pos)).and
    (Measure.quasiMeasurePreserving_snd.ae M.claim_nonneg)

lemma ae_isRegularScenario (M : DividendModel ι) : ∀ᵐ ω ∂M.law, IsRegularScenario ω :=
  ae_all_iff.2 fun k ↦ (measurePreserving_eval_infinitePi
    (fun _ : ℕ ↦ (expMeasure M.intensity).prod M.claimLaw) k).quasiMeasurePreserving.ae
      M.ae_firstClaim

/-- **Integration over the scenarios**, first over the scenario after the first claim. -/
lemma lintegral_law (M : DividendModel ι) {f : Scenario ι → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂M.law
      = ∫⁻ z, ∫⁻ ω, f (cons z ω) ∂M.law ∂(expMeasure M.intensity).prod M.claimLaw := by
  conv_lhs => rw [← map_cons_law M]
  rw [lintegral_map hf measurable_cons]
  exact lintegral_prod _ (hf.comp measurable_cons).aemeasurable

/-- Only finitely many claims arrive in a bounded time. -/
lemma ae_tendsto_claimTime (M : DividendModel ι) :
    ∀ᵐ ω ∂M.law, Tendsto (claimTime ω) atTop atTop := by
  set X : ℕ → Scenario ι → ℝ := fun k ω ↦ (ω k).1
  have hP (k : ℕ) : MeasurePreserving (X k) M.law (expMeasure M.intensity) :=
    measurePreserving_fst.comp (measurePreserving_eval_infinitePi _ k)
  have hint : Integrable (X 0) M.law := (hP 0).integrable_comp_of_integrable
    (g := id) (memLp_one_iff_integrable.1 (memLp_id_expMeasure M.intensity_pos 1))
  have hindep : iIndepFun X M.law :=
    iIndepFun_infinitePi (X := fun _ (z : ℝ × (ι → ℝ)) ↦ z.1) fun _ ↦ measurable_fst
  have hmean : ∫ ω, X 0 ω ∂M.law = 1 / M.intensity := by
    rw [← integral_id_expMeasure M.intensity_pos, ← (hP 0).map_eq,
      integral_map (hP 0).aemeasurable aestronglyMeasurable_id]
    rfl
  filter_upwards [strong_law_ae_real X hint (fun i j hij ↦ hindep.indepFun hij) fun k ↦
    ⟨(hP k).aemeasurable, (hP 0).aemeasurable, by rw [(hP k).map_eq, (hP 0).map_eq]⟩] with ω hω
  rw [hmean] at hω
  refine (hω.pos_mul_atTop (one_div_pos.2 M.intensity_pos) tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hn)

/-! ### What is known before the first claim -/

/-- Before the first claim, no event of the past tells two scenarios apart. -/
private lemma mem_iff_of_lt_claimTime {t : ℝ} {A : Set (Scenario ι)}
    (hA : MeasurableSet[claimFiltration ι t] A) {ω ω' : Scenario ι}
    (h : ∀ n, t < claimTime ω (n + 1)) (h' : ∀ n, t < claimTime ω' (n + 1)) :
    ω ∈ A ↔ ω' ∈ A := by
  induction A, hA using MeasurableSpace.generateFrom_induction with
  | hC A hA _ =>
    obtain ⟨n, B, -, rfl⟩ := hA
    exact iff_of_false (fun hω ↦ (h n).not_ge hω.1) (fun hω ↦ (h' n).not_ge hω.1)
  | empty => simp
  | compl A _ ih => exact not_congr ih
  | iUnion s _ ih => simp only [mem_iUnion, ih]

/-- Seen from a scenario that begins with `z`, the information at time `z.1 + u` is the information
at time `u` about the scenario after the first claim. -/
private lemma measurable_cons_claimFiltration (z : ℝ × (ι → ℝ)) (u : ℝ) :
    Measurable[claimFiltration ι u, claimFiltration ι (z.1 + u)] (cons z) := by
  refine @measurable_generateFrom _ _ (claimFiltration ι u) _ _ ?_
  rintro _ ⟨n, B, hB, rfl⟩
  cases n with
  | zero =>
    by_cases h : z.1 ≤ z.1 + u ∧ (z.1, z.2) ∈ B
    · convert @MeasurableSet.univ _ (claimFiltration ι u)
      ext ω
      simpa [claimTime_one] using h
    · convert @MeasurableSet.empty _ (claimFiltration ι u)
      ext ω
      simpa [claimTime_one] using h
  | succ n =>
    refine MeasurableSpace.measurableSet_generateFrom
      ⟨n, (fun y : ℝ × (ι → ℝ) ↦ (z.1 + y.1, y.2)) ⁻¹' B, (by fun_prop : Measurable _) hB, ?_⟩
    ext ω
    simp [claimTime_cons_succ]

/-! ### Paths that are glued at one time -/

/-- The path that is `f` before time `s`, and `g` from time `s` on. -/
noncomputable def splice (s : ℝ) (f g : ℝ → ℝ) (hf : Monotone f) (hg : Monotone g)
    (hfc : ∀ u, ContinuousWithinAt f (Ici u) u) (hgc : ∀ u, ContinuousWithinAt g (Ici u) u)
    (h : ∀ u < s, f u ≤ g s) : StieltjesFunction ℝ where
  toFun u := if u < s then f u else g u
  mono' u v huv := by
    dsimp only
    split_ifs with hu hv hv
    · exact hf huv
    · exact (h u hu).trans (hg (not_lt.1 hv))
    · exact absurd (huv.trans_lt hv) hu
    · exact hg huv
  right_continuous' u := by
    rcases lt_or_ge u s with hu | hu
    · refine (hfc u).congr_of_eventuallyEq ?_ (ite_eq_left hu)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with v hv
      exact ite_eq_left (show v < s from hv)
    · exact (hgc u).congr (fun v hv ↦ ite_eq_right (not_lt.2 (hu.trans hv)))
        (ite_eq_right (not_lt.2 hu))

section Splice

variable {s : ℝ} {f g : ℝ → ℝ} {hf : Monotone f} {hg : Monotone g}
  {hfc : ∀ u, ContinuousWithinAt f (Ici u) u} {hgc : ∀ u, ContinuousWithinAt g (Ici u) u}
  {h : ∀ u < s, f u ≤ g s} {u : ℝ}

lemma splice_of_lt (hu : u < s) : splice s f g hf hg hfc hgc h u = f u := ite_eq_left hu

lemma splice_of_le (hu : s ≤ u) : splice s f g hf hg hfc hgc h u = g u := ite_eq_right (not_lt.2 hu)

end Splice

lemma leftLim_eq_of_eqOn {f g : ℝ → ℝ} {r s y : ℝ} (hg : Tendsto g (𝓝[<] s) (𝓝 y)) (hr : r < s)
    (h : EqOn f g (Ioo r s)) : leftLim f s = y :=
  leftLim_eq_of_tendsto (hg.congr' (by
    filter_upwards [Ioo_mem_nhdsLT hr] with u hu using (h hu).symm))

lemma nonneg_of_zero_of_neg {D : StieltjesFunction ℝ} (hD : ∀ t < 0, D t = 0) (t : ℝ) :
    0 ≤ D t := by
  rcases lt_or_ge t 0 with h | h
  · exact (hD t h).ge
  · exact (hD (-1) (by norm_num)).ge.trans (D.mono (by linarith))

/-- The payments of the path `D` from time `s` on, a payment at time `s` included. -/
noncomputable def shiftPath (D : StieltjesFunction ℝ) (s : ℝ) : StieltjesFunction ℝ :=
  splice 0 (fun _ ↦ 0) (fun u ↦ D (s + u) - leftLim D s) monotone_const
    (fun _ _ h ↦ sub_le_sub_right (D.mono (by linarith)) _) (fun _ ↦ continuousWithinAt_const)
    (fun u ↦ ((D.right_continuous (s + u)).comp (by fun_prop) fun _ hv ↦
      add_le_add_right (mem_Ici.1 hv) s).sub continuousWithinAt_const)
    fun _ _ ↦ sub_nonneg.2 (D.mono.leftLim_le (by linarith))

lemma shiftPath_of_neg (D : StieltjesFunction ℝ) (s : ℝ) {u : ℝ} (hu : u < 0) :
    shiftPath D s u = 0 := splice_of_lt hu

lemma shiftPath_of_nonneg (D : StieltjesFunction ℝ) (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    shiftPath D s u = D (s + u) - leftLim D s := splice_of_le hu

lemma leftLim_shiftPath (D : StieltjesFunction ℝ) (s : ℝ) {u : ℝ} (hu : 0 < u) :
    leftLim (shiftPath D s) u = leftLim D (s + u) - leftLim D s := by
  have h1 : Tendsto (fun v ↦ s + v) (𝓝[<] u) (𝓝[<] (s + u)) :=
    tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous _).tendsto u).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun v hv ↦ add_lt_add_right (mem_Iio.1 hv) s⟩
  refine leftLim_eq_of_tendsto
    ((((D.mono.tendsto_leftLim (s + u)).comp h1).sub_const (leftLim D s)).congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT hu] with v hv
  exact (shiftPath_of_nonneg D s hv.1.le).symm

/-! ### The path before the first claim -/

/-- A scenario without a claim up to time `t`. -/
private def quiet (ι : Type*) (t : ℝ) : Scenario ι := fun _ ↦ (|t| + 1, 0)

private lemma isRegularScenario_quiet (t : ℝ) : IsRegularScenario (quiet ι t) :=
  fun _ ↦ ⟨by simp only [quiet]; positivity, le_rfl⟩

private lemma lt_claimTime_quiet {s t : ℝ} (h : s < |t| + 1) (n : ℕ) :
    s < claimTime (quiet ι t) (n + 1) :=
  h.trans_le ((claimTime_one _).symm.trans_le ((isRegularScenario_quiet t).claimTime_one_le n))

namespace Strategy

variable {M : DividendModel ι} {x : ι → ℝ}

private lemma pay_eq_pay (L : M.Strategy x) {ω ω' : Scenario ι} {t : ℝ}
    (h : ∀ n, t < claimTime ω (n + 1)) (h' : ∀ n, t < claimTime ω' (n + 1)) (i : ι) :
    L.pay ω i t = L.pay ω' i t :=
  (mem_iff_of_lt_claimTime (L.adapted i t (measurableSet_singleton (L.pay ω' i t))) h h').2 rfl

/-- The payments of company `i` as long as no claim has arrived. -/
def pre (L : M.Strategy x) (i : ι) : StieltjesFunction ℝ where
  toFun t := L.pay (fun _ ↦ (|t| + 1, 0)) i t
  mono' s t hst := by
    change L.pay (quiet ι s) i s ≤ L.pay (quiet ι t) i t
    rw [L.pay_eq_pay (ω' := quiet ι t) (lt_claimTime_quiet (by linarith [le_abs_self s]))
      (lt_claimTime_quiet (by linarith [le_abs_self t]))]
    exact (L.pay _ i).mono hst
  right_continuous' t := by
    refine ((L.pay (quiet ι t) i).right_continuous t).congr_of_eventuallyEq ?_ rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show t < |t| + 1 by linarith [le_abs_self t]))] with u hu
    exact L.pay_eq_pay (ω := quiet ι u) (lt_claimTime_quiet (by linarith [le_abs_self u]))
      (lt_claimTime_quiet hu) i

/-- Before the first claim the payments are the same in all regular scenarios. -/
lemma pay_eq_pre (L : M.Strategy x) {ω : Scenario ι} (hω : IsRegularScenario ω) {t : ℝ}
    (h : t < claimTime ω 1) (i : ι) : L.pay ω i t = L.pre i t :=
  L.pay_eq_pay (ω' := quiet ι t) (fun n ↦ h.trans_le (hω.claimTime_one_le n))
    (lt_claimTime_quiet (by linarith [le_abs_self t])) i

lemma pre_of_neg (L : M.Strategy x) (i : ι) {t : ℝ} (ht : t < 0) : L.pre i t = 0 :=
  L.pay_of_neg _ i t ht

lemma pre_nonneg (L : M.Strategy x) (i : ι) (t : ℝ) : 0 ≤ L.pre i t :=
  nonneg_of_zero_of_neg (fun _ ↦ L.pre_of_neg i) t

/-- The surplus as long as no claim has arrived. -/
def surplus (L : M.Strategy x) (u : ℝ) : ι → ℝ := fun i ↦ x i + u * M.premium i - L.pre i u

lemma surplus_nonneg (L : M.Strategy x) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ L.surplus u := by
  intro i
  have h := L.covered (quiet ι u) (isRegularScenario_quiet u) 0 u (by simpa using hu)
    (lt_claimTime_quiet (by linarith [le_abs_self u]) 0) (by simp) i
  rw [reserve_apply, Finset.sum_range_zero, sub_zero] at h
  exact sub_nonneg.2 h

/-- The strategy pays nothing before `t` and before the first claim iff its path before the first
claim is zero up to `t`. -/
lemma paysNothingBefore_iff (L : M.Strategy x) (t : ℝ) :
    L.PaysNothingBefore t ↔ ∀ s < t, ∀ i, L.pre i s = 0 := by
  refine ⟨fun h s hs i ↦ ?_, fun h ω hω s hs hs' i ↦ (L.pay_eq_pre hω hs' i).trans (h s hs i)⟩
  exact h (quiet ι s) (isRegularScenario_quiet s) s hs
    (lt_claimTime_quiet (by linarith [le_abs_self s]) 0) i

/-! ### The strategy after the first claim -/

/-- The surplus just after a first claim `z`, before payments at the claim time. -/
noncomputable def left (L : M.Strategy x) (z : ℝ × (ι → ℝ)) : ι → ℝ :=
  fun i ↦ x i + z.1 * M.premium i - leftLim (L.pre i) z.1 - z.2 i

lemma leftLim_pay_cons (L : M.Strategy x) {z : ℝ × (ι → ℝ)} (hz : 0 < z.1 ∧ 0 ≤ z.2)
    {ω : Scenario ι} (hω : IsRegularScenario ω) (i : ι) :
    leftLim (L.pay (cons z ω) i) z.1 = leftLim (L.pre i) z.1 :=
  leftLim_eq_of_eqOn ((L.pre i).mono.tendsto_leftLim _) hz.1 fun _ hu ↦
    L.pay_eq_pre (isRegularScenario_cons.2 ⟨hz, hω⟩) (hu.2.trans_eq (claimTime_cons_one z ω).symm) i

lemma ruinAt_zero_iff (L : M.Strategy x) {z : ℝ × (ι → ℝ)} (hz : 0 < z.1 ∧ 0 ≤ z.2)
    {ω : Scenario ι} (hω : IsRegularScenario ω) :
    M.RuinAt x (fun i ↦ L.pay (cons z ω) i) (cons z ω) 0 ↔ ¬ 0 ≤ L.left z := by
  simp only [RuinAt, Pi.le_def, not_forall, not_le, zero_add, claimTime_one, cons_zero,
    L.leftLim_pay_cons hz hω, reserve_apply, Finset.sum_range_one, left, Pi.zero_apply]
  exact exists_congr fun i ↦ by constructor <;> intro h <;> linarith

lemma ruinAt_succ_iff (L : M.Strategy x) {z : ℝ × (ι → ℝ)} (hz : 0 < z.1 ∧ 0 ≤ z.2)
    {ω : Scenario ι} (hω : IsRegularScenario ω) (n : ℕ) :
    M.RuinAt x (fun i ↦ L.pay (cons z ω) i) (cons z ω) (n + 1)
      ↔ M.RuinAt (L.left z) (fun i ↦ shiftPath (L.pay (cons z ω) i) z.1) ω n := by
  refine exists_congr fun i ↦ ?_
  rw [claimTime_cons_succ, leftLim_shiftPath _ _ (hω.claimTime_pos n), L.leftLim_pay_cons hz hω]
  simp only [reserve_apply, Finset.sum_range_succ' _ (n + 1), cons_zero, cons_succ, left, add_mul]
  constructor <;> intro h <;> linarith

/-- The strategy after a first claim `z` that is survived. -/
noncomputable def afterClaim (L : M.Strategy x) (z : ℝ × (ι → ℝ)) (hz : 0 < z.1 ∧ 0 ≤ z.2)
    (h0 : 0 ≤ L.left z) : M.Strategy (L.left z) where
  pay ω i := shiftPath (L.pay (cons z ω) i) z.1
  pay_of_neg _ _ _ := shiftPath_of_neg _ _
  adapted i u := by
    rcases lt_or_ge u 0 with hu | hu
    · simp_rw [shiftPath_of_neg _ _ hu]
      exact measurable_const
    · simp_rw [shiftPath_of_nonneg _ _ hu]
      have hm (v : ℝ) (hv : v ≤ u) :
          Measurable[claimFiltration ι u] fun ω ↦ L.pay (cons z ω) i (z.1 + v) :=
        ((L.adapted i (z.1 + v)).comp (measurable_cons_claimFiltration z v)).mono
          ((claimFiltration ι).mono hv) le_rfl
      have hpos (n : ℕ) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      refine (hm u le_rfl).sub ?_
      refine @measurable_of_tendsto_metrizable _ _ (claimFiltration ι u) _ _ _ _
        (fun n : ℕ ↦ fun ω ↦ L.pay (cons z ω) i (z.1 + -(1 / ((n : ℝ) + 1)))) _
        (fun n ↦ hm _ (by linarith [hpos n])) (tendsto_pi_nhds.2 fun ω ↦ ?_)
      refine ((L.pay (cons z ω) i).mono.tendsto_leftLim z.1).comp (tendsto_nhdsWithin_iff.2
        ⟨?_, Eventually.of_forall fun n ↦ by simpa using hpos n⟩)
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg.const_add z.1
  covered ω hω n t hnt htn hr i := by
    have h := L.covered (cons z ω) (isRegularScenario_cons.2 ⟨hz, hω⟩) (n + 1) (z.1 + t)
      (by rw [claimTime_cons_succ]; linarith) (by rw [claimTime_cons_succ]; linarith) ?_ i
    · rw [shiftPath_of_nonneg _ _ ((hω.claimTime_nonneg n).trans hnt), L.leftLim_pay_cons hz hω]
      simp only [reserve_apply, Finset.sum_range_succ' _ n, cons_zero, cons_succ, left,
        add_mul] at h ⊢
      linarith
    · rintro (_ | k) hk
      · exact (L.ruinAt_zero_iff hz hω).not.2 (not_not.2 h0)
      · exact (L.ruinAt_succ_iff hz hω k).not.2 (hr k (by omega))
  frozen ω hω n hn t ht i := by
    have h := L.frozen (cons z ω) (isRegularScenario_cons.2 ⟨hz, hω⟩) (n + 1)
      ((L.ruinAt_succ_iff hz hω n).2 hn) (z.1 + t) (by rw [claimTime_cons_succ]; linarith) i
    rw [shiftPath_of_nonneg _ _ ((hω.claimTime_nonneg _).trans ht),
      leftLim_shiftPath _ _ (hω.claimTime_pos n), h, claimTime_cons_succ]

end Strategy

/-! ### The value, from the first claim on -/

variable [Fintype ι] {M : DividendModel ι} {x : ι → ℝ}

/-- The law of the clock that rings at the first claim or at the end of an independent exponential
lifetime with the discount rate, whichever is first. -/
noncomputable abbrev clock (M : DividendModel ι) : Measure ℝ :=
  expMeasure (M.discount + M.intensity)

omit [Fintype ι] in
lemma clock_rate_pos (M : DividendModel ι) : 0 < M.discount + M.intensity :=
  add_pos M.discount_pos M.intensity_pos

instance (M : DividendModel ι) : IsProbabilityMeasure M.clock :=
  isProbabilityMeasure_expMeasure M.clock_rate_pos

lemma dotProduct_weight_nonneg (M : DividendModel ι) {d : ι → ℝ} (hd : 0 ≤ d) :
    0 ≤ M.weight ⬝ᵥ d :=
  dotProduct_nonneg_of_nonneg (fun i ↦ (M.weight_pos i).le) hd

/-- The payoff is the expected sum of the payments up to an exponential time with the discount
rate. -/
lemma payoff_eq (M : DividendModel ι) {D : ι → StieltjesFunction ℝ}
    (hD : ∀ i, ∀ t < 0, D i t = 0) :
    M.payoff D = ∫⁻ u, ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ D i u) ∂expMeasure M.discount := by
  have h (u : ℝ) : ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ D i u)
      = ∑ i, ENNReal.ofReal (M.weight i) * ENNReal.ofReal (D i u) := by
    rw [dotProduct, ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      mul_nonneg (M.weight_pos i).le (nonneg_of_zero_of_neg (hD i) u)]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.ofReal_mul (M.weight_pos i).le
  simp_rw [payoff, lintegral_exp_stieltjes M.discount_pos _ (hD _), h]
  rw [lintegral_finsetSum _ fun i _ ↦ ((D i).mono.measurable.ennreal_ofReal).const_mul _]
  exact Finset.sum_congr rfl fun i _ ↦ (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

namespace Strategy

omit [Fintype ι] in
/-- The payments of a strategy are jointly measurable in the scenario and the time. -/
lemma measurable_pay (L : M.Strategy x) (i : ι) :
    Measurable fun q : Scenario ι × ℝ ↦ L.pay q.1 i q.2 := by
  have h : IsStronglyProgressive (claimFiltration ι) fun t ω ↦ L.pay ω i t :=
    StronglyAdapted.isStronglyProgressive_of_rightContinuous
      (fun t ↦ (L.adapted i t).stronglyMeasurable)
      fun ω t ↦ ((L.pay ω i).right_continuous t).mono Ioi_subset_Ici_self
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) q ↦ L.pay q.1 i (min q.2 n))
    (fun n ↦ ?_) (tendsto_pi_nhds.2 fun q ↦ tendsto_atTop_of_eventually_const (i₀ := ⌈q.2⌉₊)
      fun n hn ↦ by rw [min_eq_left (Nat.ceil_le.1 hn)])
  have hg : Measurable[_, MeasurableSpace.prod inferInstance (claimFiltration ι n)]
      fun q : Scenario ι × ℝ ↦ ((⟨min q.2 n, min_le_right _ _⟩ : Iic (n : ℝ)), q.1) :=
    Measurable.prodMk (by fun_prop) (measurable_fst.mono le_rfl ((claimFiltration ι).le n))
  exact ((h n).comp_measurable hg).measurable

/-- The payoff of a strategy is a random variable. -/
lemma measurable_payoff (L : M.Strategy x) : Measurable fun ω ↦ M.payoff (L.pay ω) := by
  have := isProbabilityMeasure_expMeasure M.discount_pos
  simp_rw [M.payoff_eq (L.pay_of_neg _)]
  refine Measurable.lintegral_prod_right' (f := fun q : Scenario ι × ℝ ↦
    ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pay q.1 i q.2)) (Measurable.ennreal_ofReal ?_)
  exact Finset.measurable_sum _ fun i _ ↦ (L.measurable_pay i).const_mul _

/-- The value of a strategy is its expected payoff along the claims of a Poisson process `N` with
the rate of `M`, with i.i.d. sizes `U` of the claim law of `M`, independent of `N`. -/
lemma value_eq_lintegral (L : M.Strategy x) {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ} {rate : ℝ≥0} (hN : IsPoissonProcess N rate P)
    (hrate : (rate : ℝ) = M.intensity) {U : ℕ → Ω → ι → ℝ} (hU : ∀ k, Measurable (U k))
    (hlaw : ∀ k, P.map (U k) = M.claimLaw) (hindep : iIndepFun U P)
    (hNU : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ U k ω) P) :
    L.value = ∫⁻ ω, M.payoff (L.pay fun k ↦ (interarrival N k ω, U k ω)) ∂P :=
  ((M.hasLaw_scenario hN hrate hU hlaw hindep hNU).lintegral_comp
    L.measurable_payoff.aemeasurable).symm

/-- The discounted payments up to and including the first claim `z`, and then `v` at the surplus
after it, if the claim is survived. -/
private noncomputable def split (L : M.Strategy x) (v : (ι → ℝ) → ℝ≥0∞) (z : ℝ × (ι → ℝ)) :
    ℝ≥0∞ :=
  open scoped Classical in
  ∫⁻ u in Iio z.1, ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u) ∂expMeasure M.discount
    + ENNReal.ofReal (Real.exp (-(M.discount * z.1))) *
      ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ leftLim (L.pre i) z.1)
    + ENNReal.ofReal (Real.exp (-(M.discount * z.1))) *
      (if 0 ≤ L.left z then v (L.left z) else 0)

/-- The payoff in a scenario whose first claim is `z`. -/
private lemma payoff_cons (L : M.Strategy x) {z : ℝ × (ι → ℝ)} (hz : 0 < z.1 ∧ 0 ≤ z.2)
    {ω : Scenario ι} (hω : IsRegularScenario ω) {D : ι → StieltjesFunction ℝ}
    (hD0 : ∀ i, ∀ t < 0, D i t = 0)
    (hD : ∀ i u, 0 < u → L.pay (cons z ω) i (z.1 + u) = leftLim (L.pre i) z.1 + D i u) :
    M.payoff (L.pay (cons z ω)) =
      ∫⁻ u in Iio z.1, ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u) ∂expMeasure M.discount
      + ENNReal.ofReal (Real.exp (-(M.discount * z.1))) *
        ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ leftLim (L.pre i) z.1)
      + ENNReal.ofReal (Real.exp (-(M.discount * z.1))) * M.payoff D := by
  have := isProbabilityMeasure_expMeasure M.discount_pos
  have h0 : 0 ≤ fun i ↦ leftLim (L.pre i) z.1 := fun i ↦
    (L.pre_nonneg i (z.1 - 1)).trans ((L.pre i).mono.le_leftLim (by linarith))
  rw [M.payoff_eq (L.pay_of_neg _), M.payoff_eq hD0,
    lintegral_expMeasure_split M.discount_pos hz.1.le, add_assoc]
  congr 1
  · refine setLIntegral_congr_fun measurableSet_Iio fun u hu ↦ ?_
    simp only [L.pay_eq_pre (isRegularScenario_cons.2 ⟨hz, hω⟩)
      (hu.out.trans_eq (claimTime_cons_one z ω).symm)]
  · rw [← mul_add]
    congr 1
    refine (lintegral_congr_ae (g := fun u ↦ ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦
      leftLim (L.pre i) z.1) + ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ D i u)) ?_).trans
      (by simp [lintegral_add_left measurable_const])
    filter_upwards [ae_expMeasure_pos M.discount_pos] with u hu
    simp_rw [hD _ u hu]
    rw [← ENNReal.ofReal_add (M.dotProduct_weight_nonneg h0) (M.dotProduct_weight_nonneg
      fun i ↦ nonneg_of_zero_of_neg (hD0 i) _), ← dotProduct_add]
    rfl

/-- The expected payoff in the scenarios with first claim `z`, if the claim is survived. -/
private lemma lintegral_payoff_cons_of_nonneg (L : M.Strategy x) {z : ℝ × (ι → ℝ)}
    (hz : 0 < z.1 ∧ 0 ≤ z.2) (h0 : 0 ≤ L.left z) :
    ∫⁻ ω, M.payoff (L.pay (cons z ω)) ∂M.law
      = L.split (fun _ ↦ (L.afterClaim z hz h0).value) z := by
  rw [split, ite_eq_left h0, value, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (lintegral_congr_ae ?_).trans ((lintegral_add_left measurable_const _).trans
    (congrArg₂ (· + ·)
      ((lintegral_const _).trans ((congrArg _ measure_univ).trans (mul_one _))) rfl))
  filter_upwards [ae_isRegularScenario M] with ω hω
  refine L.payoff_cons hz hω ((L.afterClaim z hz h0).pay_of_neg ω) fun i u hu ↦ ?_
  change _ = _ + shiftPath _ _ _
  rw [shiftPath_of_nonneg _ _ hu.le, L.leftLim_pay_cons hz hω]
  ring

/-- The expected payoff in the scenarios with first claim `z`, if the claim is ruin. -/
private lemma lintegral_payoff_cons_of_not_nonneg (L : M.Strategy x) {z : ℝ × (ι → ℝ)}
    (hz : 0 < z.1 ∧ 0 ≤ z.2) (h0 : ¬ 0 ≤ L.left z) (v : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ ω, M.payoff (L.pay (cons z ω)) ∂M.law = L.split v z := by
  have h : ∀ᵐ ω ∂M.law, M.payoff (L.pay (cons z ω)) = L.split v z := by
    filter_upwards [ae_isRegularScenario M] with ω hω
    rw [L.payoff_cons hz hω (D := 0) (fun i t _ ↦ rfl) fun i u hu ↦ ?_]
    · rw [split, ite_eq_right h0]
      simp [payoff]
    · rw [L.frozen (cons z ω) (isRegularScenario_cons.2 ⟨hz, hω⟩) 0 ((L.ruinAt_zero_iff hz hω).2 h0)
        (z.1 + u) (by simpa [claimTime_one] using hu.le) i]
      simp [claimTime_one, L.leftLim_pay_cons hz hω]
  rw [lintegral_congr_ae h]
  simp

/-- The expected payments until the clock rings, and then the average of `v` over the surplus after
the first claim, if the clock was the first claim and this claim is survived. -/
noncomputable def total (L : M.Strategy x) (v : (ι → ℝ) → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u, ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u) ∂M.clock
    + ENNReal.ofReal (M.intensity / (M.discount + M.intensity)) *
      ∫⁻ u, ∫⁻ α in Iic (L.surplus u), v (L.surplus u - α) ∂M.claimLaw ∂M.clock

private lemma lintegral_split (L : M.Strategy x) (v : (ι → ℝ) → ℝ≥0∞) :
    ∫⁻ s, ∫⁻ α, L.split v (s, α) ∂M.claimLaw ∂expMeasure M.intensity = L.total v := by
  classical
  have hg : Measurable fun u ↦ ENNReal.ofReal (M.weight ⬝ᵥ fun i ↦ L.pre i u) :=
    Measurable.ennreal_ofReal (Finset.measurable_sum _ fun i _ ↦
      (L.pre i).mono.measurable.const_mul _)
  -- for almost every time the path before the first claim does not jump
  have hj : ∀ᵐ s ∂expMeasure M.intensity, ∀ i, leftLim (L.pre i) s = L.pre i s :=
    ae_all_iff.2 fun i ↦ (L.pre i).countable_leftLim_ne.ae_notMem _ |>.mono fun s hs ↦ not_not.1 hs
  simp only [split]
  simp_rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const, measure_univ, mul_one]
  rw [total, ← lintegral_expMeasure_stopped M.discount_pos M.intensity_pos hg]
  refine lintegral_congr_ae ?_
  filter_upwards [hj] with s hs
  have e1 (α : ι → ℝ) : L.left (s, α) = L.surplus s - α := by
    ext i
    simp [left, surplus, hs i]
  simp only [hs, e1, sub_nonneg]
  congr 2
  rw [← lintegral_indicator measurableSet_Iic]
  exact lintegral_congr fun α ↦ by simp [indicator_apply]

/-- **Conditioning on the first claim.** The value of a strategy is at most the discounted total of
its payments before the first claim and of the optimal value of the surplus after it. -/
theorem value_le_total (L : M.Strategy x) : L.value ≤ L.total M.value := by
  rw [value, lintegral_law M L.measurable_payoff, ← L.lintegral_split]
  refine (lintegral_mono_ae ?_).trans (lintegral_prod_le _)
  filter_upwards [M.ae_firstClaim] with z hz
  by_cases h0 : 0 ≤ L.left z
  · rw [L.lintegral_payoff_cons_of_nonneg hz h0, split, split, ite_eq_left h0, ite_eq_left h0]
    gcongr
    exact (L.afterClaim z hz h0).value_le_value
  · rw [L.lintegral_payoff_cons_of_not_nonneg hz h0]

/-- Conditioning on the first claim, if the value after it is known exactly. -/
theorem value_eq (L : M.Strategy x) {v : (ι → ℝ) → ℝ≥0∞}
    (hv : ∀ z (hz : 0 < z.1 ∧ 0 ≤ z.2) (h0 : 0 ≤ L.left z),
      (L.afterClaim z hz h0).value = v (L.left z)) : L.value = L.total v := by
  have h : (fun z ↦ ∫⁻ ω, M.payoff (L.pay (cons z ω)) ∂M.law)
      =ᵐ[(expMeasure M.intensity).prod M.claimLaw] L.split v := by
    filter_upwards [M.ae_firstClaim] with z hz
    by_cases h0 : 0 ≤ L.left z
    · rw [L.lintegral_payoff_cons_of_nonneg hz h0, split, split, hv z hz h0]
    · rw [L.lintegral_payoff_cons_of_not_nonneg hz h0]
  have hm : Measurable fun z ↦ ∫⁻ ω, M.payoff (L.pay (cons z ω)) ∂M.law :=
    (L.measurable_payoff.comp measurable_cons).lintegral_prod_right'
  rw [value, lintegral_law M L.measurable_payoff, ← L.lintegral_split, lintegral_congr_ae h,
    lintegral_prod _ (hm.aemeasurable.congr h)]

/-! ### The initial surplus and all premiums bound the value -/

omit [Fintype ι] in
lemma pay_le (L : M.Strategy x) {ω : Scenario ι} (hω : IsRegularScenario ω)
    (hω' : Tendsto (claimTime ω) atTop atTop) {t : ℝ} (ht : 0 ≤ t) (i : ι) :
    L.pay ω i t ≤ x i + t * M.premium i := by
  classical
  have hres (n : ℕ) {u : ℝ} (hu : u ≤ t) : M.reserve x ω n u i ≤ x i + t * M.premium i := by
    have h1 : 0 ≤ ∑ k ∈ Finset.range n, (ω k).2 i := Finset.sum_nonneg fun k _ ↦ (hω k).2 i
    have h2 := mul_le_mul_of_nonneg_right hu (M.premium_pos i).le
    rw [reserve_apply]
    linarith
  by_cases hr : ∃ k, claimTime ω (k + 1) ≤ t ∧ M.RuinAt x (fun i ↦ L.pay ω i) ω k
  · -- after ruin nothing changes, and before it the payments are covered
    set k := Nat.find hr
    obtain ⟨hkt, hkr⟩ := Nat.find_spec hr
    rw [L.frozen ω hω k hkr t hkt i]
    refine le_of_tendsto ((L.pay ω i).mono.tendsto_leftLim _) ?_
    filter_upwards [Ioo_mem_nhdsLT (hω.strictMono_claimTime (Nat.lt_succ_self k))] with u hu
    have hut : u ≤ t := hu.2.le.trans hkt
    refine (L.covered ω hω k u hu.1.le hu.2 (fun j hj hjr ↦ Nat.find_min hr hj ⟨?_, hjr⟩) i).trans
      (hres k hut)
    exact (hω.strictMono_claimTime.monotone (by omega : j + 1 ≤ k)).trans (hu.1.le.trans hut)
  · push Not at hr
    have hex : ∃ n, t < claimTime ω n := (hω'.eventually_gt_atTop t).exists
    obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h ↦ by
      have := Nat.find_spec hex
      rw [h, claimTime_zero] at this
      linarith
    have h1 : claimTime ω n ≤ t := not_lt.1 (Nat.find_min hex (by omega))
    refine (L.covered ω hω n t h1 (hn ▸ Nat.find_spec hex) (fun k hk ↦ hr k ?_) i).trans
      (hres n le_rfl)
    exact (hω.strictMono_claimTime.monotone (by omega : k + 1 ≤ n)).trans h1

/-- The value is at most that of the whole initial surplus and all future premiums. -/
theorem value_le_ofReal (L : M.Strategy x) (hx : 0 ≤ x) :
    L.value ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium / M.discount) := by
  have h : ∀ᵐ ω ∂M.law, M.payoff (L.pay ω)
      ≤ ENNReal.ofReal (M.weight ⬝ᵥ x + M.weight ⬝ᵥ M.premium / M.discount) := by
    filter_upwards [ae_isRegularScenario M, ae_tendsto_claimTime M] with ω hω hω'
    rw [M.payoff_eq (L.pay_of_neg ω), ← lintegral_affine_expMeasure M.discount_pos
      (M.dotProduct_weight_nonneg hx) (M.dotProduct_weight_nonneg fun i ↦ (M.premium_pos i).le)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_expMeasure_pos M.discount_pos] with u hu
    refine ENNReal.ofReal_le_ofReal ((dotProduct_le_dotProduct_of_nonneg_left
      (fun i ↦ L.pay_le hω hω' hu.le i) fun i ↦ (M.weight_pos i).le).trans_eq ?_)
    rw [mul_comm, ← smul_eq_mul, ← dotProduct_smul, ← dotProduct_add]
    rfl
  exact (lintegral_mono_ae h).trans_eq (by simp)

/-! ### The value as the value of a contract -/

/-- The dividend account: the weighted dividends paid up to time `T`, each of which earns the
discount rate from its payment on. -/
noncomputable def account (L : M.Strategy x) : Unit → ℝ≥0 → Scenario ι → ℝ := fun _ T ω ↦
  Real.exp (M.discount * T) *
    ∑ i, M.weight i * ∫ s in Iic (T : ℝ), Real.exp (-(M.discount * s)) ∂(L.pay ω i).measure

/-- The discounted weighted sum of the dividends up to time `T`. -/
private noncomputable def paid (L : M.Strategy x) (T : ℝ) (ω : Scenario ι) : ℝ≥0∞ :=
  ∑ i, ENNReal.ofReal (M.weight i) *
    ∫⁻ s in Iic T, ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω i).measure

private lemma measurable_paid (L : M.Strategy x) (T : ℝ) : Measurable (L.paid T) := by
  have := isProbabilityMeasure_expMeasure M.discount_pos
  unfold paid
  simp_rw [setLIntegral_exp_stieltjes M.discount_pos _ (L.pay_of_neg _ _)]
  exact Finset.measurable_sum _ fun i _ ↦ (Measurable.lintegral_prod_right'
    (f := fun q : Scenario ι × ℝ ↦ ENNReal.ofReal (L.pay q.1 i (min q.2 T)))
    ((L.measurable_pay i).comp (measurable_fst.prodMk
      (measurable_snd.min measurable_const))).ennreal_ofReal).const_mul _

omit [Fintype ι] in
/-- The discounted dividends up to `T` are at most the undiscounted ones. -/
private lemma setLIntegral_pay_le (L : M.Strategy x) (T : ℝ) (ω : Scenario ι) (i : ι) :
    ∫⁻ s in Iic T, ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω i).measure
      ≤ ENNReal.ofReal (L.pay ω i T) := by
  have := isProbabilityMeasure_expMeasure M.discount_pos
  rw [setLIntegral_exp_stieltjes M.discount_pos _ (L.pay_of_neg _ _)]
  exact (lintegral_mono fun u ↦ ENNReal.ofReal_le_ofReal
    ((L.pay ω i).mono (min_le_right u _))).trans_eq (by simp)

/-- The contract that pays the balance of the dividend account at time `T` is worth the expected
discounted weighted sum of the dividends up to `T`. Values are with the law of the scenarios and the
discount factor `e^{-cu}`. -/
theorem ofReal_value_account (L : M.Strategy x) (T : ℝ≥0) :
    ENNReal.ofReal ((Contract.pay T (.obs () T)).value M.law
        (fun u _ ↦ Real.exp (-(M.discount * u))) L.account)
      = ∫⁻ ω, ∑ i, ENNReal.ofReal (M.weight i) *
          ∫⁻ s in Iic (T : ℝ), ENNReal.ofReal (Real.exp (-(M.discount * s))) ∂(L.pay ω i).measure
        ∂M.law := by
  change _ = ∫⁻ ω, L.paid T ω ∂M.law
  have hfin : ∫⁻ ω, L.paid T ω ∂M.law < ∞ := by
    refine (lintegral_mono_ae (g := fun _ ↦ ∑ i, ENNReal.ofReal (M.weight i) *
      ENNReal.ofReal (x i + T * M.premium i)) ?_).trans_lt ?_
    · filter_upwards [ae_isRegularScenario M, ae_tendsto_claimTime M] with ω hω hω'
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_right ((L.setLIntegral_pay_le T ω i).trans
        (ENNReal.ofReal_le_ofReal (L.pay_le hω hω' T.coe_nonneg i))) _
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.sum_lt_top.2 fun i _ ↦
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have h (ω : Scenario ι) :
      Real.exp (-(M.discount * T)) * L.account () T ω = (L.paid T ω).toReal := by
    rw [account, ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul, paid,
      ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ((L.setLIntegral_pay_le T ω i).trans_lt ENNReal.ofReal_lt_top).ne]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (M.weight_pos i).le,
      integral_eq_lintegral_of_nonneg_ae (.of_forall fun s ↦ (Real.exp_pos _).le)
        (by fun_prop : Measurable _).aestronglyMeasurable]
  rw [Contract.value_pay]
  simp only [Payoff.eval, scenarioAt, h]
  rw [integral_toReal (L.measurable_paid T).aemeasurable
    (ae_lt_top (L.measurable_paid T) hfin.ne), ENNReal.ofReal_toReal hfin.ne]

/-- **The value of a strategy is the value of its dividend account over a long time.** It is the
least upper bound, over the dates `T`, of the values of the contracts that pay the balance of the
account at `T`. -/
theorem value_eq_iSup_account (L : M.Strategy x) :
    L.value = ⨆ T : ℝ≥0, ENNReal.ofReal ((Contract.pay T (.obs () T)).value M.law
      (fun u _ ↦ Real.exp (-(M.discount * u))) L.account) := by
  simp_rw [ofReal_value_account]
  refine le_antisymm ?_ (iSup_le fun T ↦ lintegral_mono fun ω ↦ Finset.sum_le_sum fun i _ ↦
    mul_le_mul_right (setLIntegral_le_lintegral _ _) _)
  have h : Tendsto (fun n : ℕ ↦ ∫⁻ ω, L.paid n ω ∂M.law) atTop (𝓝 L.value) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n ↦ (L.measurable_paid n).aemeasurable)
      (.of_forall fun ω m n hmn ↦ Finset.sum_le_sum fun i _ ↦ mul_le_mul_right
        (lintegral_mono_set (Iic_subset_Iic.2 (Nat.cast_le.2 hmn))) _)
      (.of_forall fun ω ↦ tendsto_finsetSum _ fun i _ ↦ ENNReal.Tendsto.const_mul
        ((aecover_Iic tendsto_natCast_atTop_atTop).lintegral_tendsto_of_countably_generated
          (by fun_prop)) (.inr ENNReal.ofReal_ne_top))
  exact le_of_tendsto' h fun n ↦ le_iSup (fun T : ℝ≥0 ↦ ∫⁻ ω, L.paid T ω ∂M.law) n

end Strategy

/-- **The optimal value as a bound for contract values.** It is the least upper bound, over all
strategies and all dates `T`, of the values of the contracts that pay at `T` the weighted dividends
up to `T`, reinvested at the discount rate. Values are with the law of the claims, which is not a
pricing measure of a market: the model has no traded asset. -/
theorem value_eq_iSup_account (M : DividendModel ι) (x : ι → ℝ) :
    M.value x = ⨆ L : M.Strategy x, ⨆ T : ℝ≥0, ENNReal.ofReal ((Contract.pay T (.obs () T)).value
      M.law (fun u _ ↦ Real.exp (-(M.discount * u))) L.account) :=
  iSup_congr fun L ↦ L.value_eq_iSup_account

/-- The value function is finite. -/
theorem value_lt_top (M : DividendModel ι) {x : ι → ℝ} (hx : 0 ≤ x) : M.value x < ∞ :=
  (iSup_le fun L ↦ L.value_le_ofReal hx).trans_lt ENNReal.ofReal_lt_top

/-- **The optimal dividend problem along a Poisson process.** Let the claims arrive at the times of
a Poisson process `N` with the rate of `M`, with i.i.d. sizes `U` of the claim law of `M`,
independent of `N`. Then the optimal value is the largest expected payoff that a strategy has along
these claims. -/
theorem value_eq_iSup_lintegral (M : DividendModel ι) (x : ι → ℝ) {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {N : ℝ≥0 → Ω → ℕ}
    {rate : ℝ≥0} (hN : IsPoissonProcess N rate P) (hrate : (rate : ℝ) = M.intensity)
    {U : ℕ → Ω → ι → ℝ} (hU : ∀ k, Measurable (U k)) (hlaw : ∀ k, P.map (U k) = M.claimLaw)
    (hindep : iIndepFun U P) (hNU : IndepFun (fun ω t ↦ N t ω) (fun ω k ↦ U k ω) P) :
    M.value x
      = ⨆ L : M.Strategy x, ∫⁻ ω, M.payoff (L.pay fun k ↦ (interarrival N k ω, U k ω)) ∂P :=
  iSup_congr fun L ↦ L.value_eq_lintegral hN hrate hU hlaw hindep hNU

end DividendModel

end MathFinLib
