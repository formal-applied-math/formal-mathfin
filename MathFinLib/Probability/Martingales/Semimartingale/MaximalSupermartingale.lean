/-
Copyright (c) 2026 axknxla. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: axknxla
-/
module

public import MathFinLib.Probability.Martingales.Semimartingale.CommonSupermartingale
public import MathFinLib.Probability.Martingales.Semimartingale.EmeryTopology

/-!
# Convergence to a maximal common supermartingale

Let `V ≥ 0` be a maximal common supermartingale of a set of laws equivalent to `P`: no increasing
process can be added to it. Let the common supermartingales `U n ≥ 0` have the same initial value,
and let `U n` increase at least as much as `V` between the times of a finite set `E n`, where these
sets exhaust a dense subset of `[0, T]`. Then `U n → V` in the semimartingale (Émery) topology on
`[0, T]`. In the proof of the optional decomposition theorem the `U n` are the wealth processes of
hedges, and so `V` is a limit of stochastic integrals in the topology in which the space of
integrals is closed.

The excess `X = U n - V` is `0` at the start and does not fall between the times of `E n`. The one
tool is that switching between two common supermartingales, on events known at the time of the
switch, gives a common supermartingale (`IsCommonSupermartingale.add_gridGain`). By maximality the
gain of such a switch is small. Three switches are used on a grid which contains `E n`.

* Hold the excess until it reaches `α`, or from the first time at which it is at most `-α`. So the
  excess is uniformly small.
* Hold it with the weight `(1 - X / 2) / 2`. The gain contains one eighth of the sum of the squared
  increments of `X`. So this sum is small.
* Let `G` be the gain of holdings `θ` with `|θ| ≤ 1`. Hold it with the weight `(1 - (M - G) / η)⁺`,
  where `M` is the running maximum of `G`. The new gain falls by at most `η`, and at the end it is
  at least `M - η` as long as the sum of squares is at most `η²`. So `M` is small.

The last statement holds for all grids and all holdings `θ` at once, and this is convergence in the
semimartingale topology.

Throughout the filtration is right-continuous and complete for the probability `P`.

## Main results

* `MathFinLib.IsMaximalSupermartingale.tendstoEmery`: convergence to a maximal common
  supermartingale.

## Implementation notes

The plan is Kramkov's ([Kramkov1996], §5): a maximal process `V + C` (Lemma 5.1), hedges which
dominate it along a dense set of times, and convergence of their wealth in the semimartingale
topology. That the excess is uniformly small is Lemma 5.2 there, and the first switch is the one of
that proof. For the convergence Kramkov passes to convex combinations of the hedges and to a law
under which their wealth processes have a canonical decomposition, and treats its two parts one
after the other. Here two more switches on finite grids give the convergence of the wealth processes
themselves. No compensator is used, and no local boundedness of the prices.

## References

* [D. O. Kramkov, *Optional decomposition of supermartingales and hedging contingent claims in
  incomplete security markets*][Kramkov1996], §5
* [F. Delbaen and W. Schachermayer, *A general version of the fundamental theorem of asset
  pricing*][DelbaenSchachermayer1994], for the convergence of maximal elements in the
  semimartingale topology

## Tags

supermartingale, semimartingale topology, Émery distance, maximal element, optional decomposition,
MSC 60G44, MSC 60G48, MSC 91G20
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MathFinLib

variable {Ω : Type*} {m : MeasurableSpace Ω} {P Q : Measure Ω} {𝓕 : Filtration ℝ≥0 m}
  {𝒬 : Set (Measure Ω)} {T : ℝ≥0} {V : ℝ≥0 → Ω → ℝ}

/-! ### Gains along a grid -/

section Grid

/-- The gain along a grid `t` of the weights `φ` in the process `C`, stopped at the time `u`. -/
private def gridGain (t : ℕ → ℝ≥0) (φ : ℕ → Ω → ℝ) (C : ℝ≥0 → Ω → ℝ) (n : ℕ) (u : ℝ≥0) (ω : Ω) :
    ℝ :=
  ∑ i ∈ Finset.range n, φ i ω * (C (min (t (i + 1)) u) ω - C (min (t i) u) ω)

/-- Along a grid one can switch between two common supermartingales. -/
private lemma IsCommonSupermartingale.add_gridGain (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    {U : ℝ≥0 → Ω → ℝ} (hV : IsCommonSupermartingale 𝓕 𝒬 T V) (hU : IsCommonSupermartingale 𝓕 𝒬 T U)
    {t : ℕ → ℝ≥0} (ht : Monotone t) (h0 : t 0 = 0) {n : ℕ} (hn : t n = T)
    {φ : ℕ → Ω → ℝ} (hφ : ∀ i, StronglyMeasurable[𝓕 (t i)] (φ i)) (hφ0 : ∀ i ω, 0 ≤ φ i ω)
    (hφ1 : ∀ i ω, φ i ω ≤ 1) :
    IsCommonSupermartingale 𝓕 𝒬 T (V + gridGain t φ (U - V) n) := by
  intro Q hQ
  have := (h𝒬 Q hQ).isProb
  have hle (i) (hi : i ≤ n) : t i ≤ T := (ht hi).trans_eq hn
  have h1 (i) (hi : i ∈ Finset.range n) := ((hU Q hQ).mul_min_sub_min (ht i.le_succ) (hφ i)
    (hφ0 i) (hφ1 i)).add ((hV Q hQ).mul_min_sub_min (ht i.le_succ)
      (φ := fun ω ↦ 1 - φ i ω) (stronglyMeasurable_const.sub (hφ i))
      (fun ω ↦ sub_nonneg.2 (hφ1 i ω)) (c := 1) fun ω ↦ by linarith [hφ0 i ω])
  have h2 : Supermartingale (∑ i ∈ Finset.range n, ((fun u ω ↦ φ i ω *
      (U (min (min (t (i + 1)) u) T) ω - U (min (min (t i) u) T) ω)) + fun u ω ↦ (1 - φ i ω) *
      (V (min (min (t (i + 1)) u) T) ω - V (min (min (t i) u) T) ω))) 𝓕 Q := by
    refine Finset.sum_induction _ (fun X ↦ Supermartingale X 𝓕 Q) (fun _ _ ↦ .add)
      (martingale_zero ℝ 𝓕 Q).supermartingale fun i hi ↦ h1 i hi
  have hV0 : Martingale (fun _ : ℝ≥0 ↦ V 0) 𝓕 Q := by
    refine ⟨fun u ↦ ?_, fun s u _ ↦ ?_⟩
    · have := (hV Q hQ).stronglyAdapted 0
      rw [min_eq_left zero_le] at this
      exact this.mono (𝓕.mono zero_le)
    · have h3 := (hV Q hQ).stronglyAdapted 0
      have h4 := (hV Q hQ).integrable 0
      rw [min_eq_left zero_le] at h3 h4
      rw [condExp_of_stronglyMeasurable (𝓕.le s) (h3.mono (𝓕.mono zero_le)) h4]
  convert hV0.supermartingale.add h2 using 1
  funext u ω
  have e : ∑ i ∈ Finset.range n, (V (min (t (i + 1)) (min u T)) ω - V (min (t i) (min u T)) ω)
      = V (min u T) ω - V 0 ω := by
    rw [Finset.sum_range_sub (fun i ↦ V (min (t i) (min u T)) ω), hn, h0,
      min_eq_right (min_le_right u T), min_eq_left zero_le]
  simp only [Pi.add_apply, Finset.sum_apply, gridGain, Pi.sub_apply]
  rw [show V (min u T) ω = V 0 ω + (V (min u T) ω - V 0 ω) by ring, ← e, add_assoc,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [min_assoc]
  ring


/-- The gain of the holdings `φ` in a sequence `x`. -/
private def seqGain (φ x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, φ i * (x (i + 1) - x i)

private lemma seqGain_succ (φ x : ℕ → ℝ) (k : ℕ) :
    seqGain φ x (k + 1) = seqGain φ x k + φ k * (x (k + 1) - x k) := Finset.sum_range_succ _ _

private lemma seqGain_congr {φ φ' x : ℕ → ℝ} {k : ℕ} (h : ∀ i < k, φ i = φ' i) :
    seqGain φ x k = seqGain φ' x k :=
  Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.1 hi)]

/-- If the holdings are frozen from the first index on at which `g` fails, then the lower bound
persists. -/
private lemma le_seqGain_of_frozen {φ φ' x : ℕ → ℝ} {g : ℕ → Prop} (hg : Antitone g) {c : ℝ}
    (h0 : φ' 0 = φ 0) (hg0 : g 0) (h1 : ∀ i, g (i + 1) → φ' (i + 1) = φ (i + 1))
    (h2 : ∀ i, ¬g (i + 1) → φ' (i + 1) = φ' i) (hL : ∀ k, g k → -c ≤ seqGain φ x k - φ k * x k)
    (k : ℕ) : (g k → ∀ i ≤ k, φ' i = φ i) ∧ -c ≤ seqGain φ' x k - φ' k * x k := by
  have h3 (k : ℕ) (hk : g k) (i : ℕ) (hi : i ≤ k) : φ' i = φ i := by
    cases i with
    | zero => exact h0
    | succ i => exact h1 i (hg hi hk)
  refine ⟨h3 k, ?_⟩
  induction k with
  | zero =>
    rw [h0]
    exact hL 0 hg0
  | succ k ih =>
    by_cases hk : g (k + 1)
    · rw [seqGain_congr fun i hi ↦ h3 _ hk i hi.le, h3 _ hk _ le_rfl]
      exact hL _ hk
    · rw [seqGain_succ, h2 k hk]
      linarith

private lemma gridGain_apply {t : ℕ → ℝ≥0} (ht : Monotone t) {φ : ℕ → Ω → ℝ} {C : ℝ≥0 → Ω → ℝ}
    {n j : ℕ} (hj : j < n) {u : ℝ≥0} (h1 : t j ≤ u) (h2 : u ≤ t (j + 1)) (ω : Ω) :
    gridGain t φ C n u ω = seqGain (φ · ω) (fun i ↦ C (t i) ω) j + φ j ω * (C u ω - C (t j) ω) := by
  rw [gridGain, ← Finset.sum_range_add_sum_Ico _ (Nat.succ_le_of_lt hj), Finset.sum_range_succ,
    min_eq_right h2, min_eq_left h1, seqGain]
  have e : ∑ i ∈ Finset.Ico j.succ n, φ i ω * (C (min (t (i + 1)) u) ω - C (min (t i) u) ω) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hi' := (Finset.mem_Ico.1 hi).1
      rw [min_eq_right (h2.trans (ht hi')), min_eq_right (h2.trans (ht (hi'.trans i.le_succ))),
        sub_self, mul_zero]
  rw [e, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi' := Finset.mem_range.1 hi
  rw [min_eq_left ((ht hi').trans h1), min_eq_left ((ht hi'.le).trans h1)]

private lemma gridGain_grid {t : ℕ → ℝ≥0} (ht : Monotone t) {φ : ℕ → Ω → ℝ} {C : ℝ≥0 → Ω → ℝ}
    {n j : ℕ} (hj : j ≤ n) (ω : Ω) :
    gridGain t φ C n (t j) ω = seqGain (φ · ω) (fun i ↦ C (t i) ω) j := by
  rcases hj.lt_or_eq with hj | rfl
  · rw [gridGain_apply ht hj le_rfl (ht j.le_succ), sub_self, mul_zero, add_zero]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [min_eq_left (ht hi'), min_eq_left (ht hi'.le)]

/-- **The gains of holdings between `0` and `1` in the excess over a maximal common supermartingale
are small**, if they do not fall much between the times of a finite set, and if switching between
the two processes keeps a lower bound. Both conditions are needed on the events `G i` only, and the
holdings are frozen as soon as one of these events fails. -/
private lemma IsMaximalSupermartingale.exists_measure_seqGain_le [IsProbabilityMeasure P]
    [𝓕.IsComplete P] [𝓕.IsRightContinuous] (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q)
    (hne : 𝒬.Nonempty) (hV : IsMaximalSupermartingale 𝓕 P 𝒬 T V) (ha : StronglyAdapted 𝓕 V)
    (hr : ∀ ω, IsRightContinuous (V · ω)) (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω)
    {E : ℕ → Finset ℝ≥0} (hE : IsTimeExhaustion E T) (c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∃ N, ∀ U : ℝ≥0 → Ω → ℝ, IsCommonSupermartingale 𝓕 𝒬 T U → U 0 =ᵐ[P] V 0 →
      (∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ U t ω) → ∀ (F : Finset ℝ≥0) (t : ℕ → ℝ≥0) (K : ℕ), IsGrid F T t K →
      E N ⊆ F → ∀ φ : ℕ → Ω → ℝ, (∀ i, StronglyMeasurable[𝓕 (t i)] (φ i)) →
      (∀ i ω, φ i ω ∈ Icc (0 : ℝ) 1) → ∀ G : ℕ → Set Ω, (∀ i, MeasurableSet[𝓕 (t i)] (G i)) →
      Antitone G → (∀ᵐ ω ∂P, ω ∈ G 0) →
      (∀ᵐ ω ∂P, ∀ k, ω ∈ G k → -c ≤ seqGain (φ · ω) (fun i ↦ U (t i) ω - V (t i) ω) k -
        φ k ω * (U (t k) ω - V (t k) ω)) →
      (∀ᵐ ω ∂P, ω ∈ G K → ∀ i j, i ≤ j → j ≤ K → t i ∈ E N → t j ∈ E N →
        seqGain (φ · ω) (fun i ↦ U (t i) ω - V (t i) ω) i ≤
          seqGain (φ · ω) (fun i ↦ U (t i) ω - V (t i) ω) j + η) →
      P (G K)ᶜ ≤ ENNReal.ofReal η →
      P {ω | ω ∈ G K ∧ ε ≤ seqGain (φ · ω) (fun i ↦ U (t i) ω - V (t i) ω) K} ≤
        ENNReal.ofReal ε := by
  classical
  obtain ⟨η, hη, N, h⟩ := hV.exists_measure_le (c := c) h𝒬 hne ha hr hb hE hε
  refine ⟨η, hη, N, fun U hU hU0 hUb F t K ht hF φ hφ hφ1 G hG hGa hG0 hL hM hGK ↦ ?_⟩
  -- the frozen holdings
  let ψ : ℕ → Ω → ℝ := fun i ↦ i.rec (φ 0) fun i ψ ↦ (G (i + 1)).piecewise (φ (i + 1)) ψ
  have hψs (i : ℕ) : ψ (i + 1) = (G (i + 1)).piecewise (φ (i + 1)) (ψ i) := rfl
  have hψm (i : ℕ) : StronglyMeasurable[𝓕 (t i)] (ψ i) := by
    induction i with
    | zero => exact hφ 0
    | succ i ih => exact (hφ (i + 1)).piecewise (hG _) (ih.mono (𝓕.mono (ht.mono i.le_succ)))
  have hψ1 (i : ℕ) (ω : Ω) : ψ i ω ∈ Icc (0 : ℝ) 1 := by
    induction i with
    | zero => exact hφ1 0 ω
    | succ i ih =>
      rw [hψs]
      by_cases hω : ω ∈ G (i + 1)
      · rw [piecewise_eq_of_mem _ _ _ hω]
        exact hφ1 _ ω
      · rwa [piecewise_eq_of_notMem _ _ _ hω]
  have hfr : ∀ᵐ ω ∂P, ∀ k, (ω ∈ G k → ∀ i ≤ k, ψ i ω = φ i ω) ∧
      -c ≤ seqGain (ψ · ω) (fun i ↦ U (t i) ω - V (t i) ω) k - ψ k ω * (U (t k) ω - V (t k) ω) := by
    filter_upwards [hL, hG0] with ω hω h0 k
    exact le_seqGain_of_frozen (φ := (φ · ω)) (φ' := (ψ · ω)) (g := fun i ↦ ω ∈ G i)
      (fun i j hij h ↦ hGa hij h) rfl h0
      (fun i hi ↦ by rw [hψs, piecewise_eq_of_mem _ _ _ hi])
      (fun i hi ↦ by rw [hψs, piecewise_eq_of_notMem _ _ _ hi]) hω k
  have htK : t K = T := ht.eq_of_le K le_rfl
  set Z := V + gridGain t ψ (U - V) K with hZ
  have hZe {j : ℕ} (hj : j ≤ K) (ω : Ω) : Z (t j) ω - V (t j) ω =
      seqGain (ψ · ω) (fun i ↦ U (t i) ω - V (t i) ω) j := by
    rw [hZ, Pi.add_apply, Pi.add_apply, gridGain_grid ht.mono hj, add_sub_cancel_left]
    rfl
  have h1 := h Z (hV.1.add_gridGain h𝒬 hU ht.mono ht.zero htK hψm (fun i ω ↦ (hψ1 i ω).1)
    fun i ω ↦ (hψ1 i ω).2) (.of_forall fun ω ↦ ?_) ?_ ?_
  · refine (measure_mono_ae ?_).trans h1
    filter_upwards [hfr] with ω h2 ⟨hω, h3⟩
    change ε ≤ Z T ω - V T ω
    rw [← htK, hZe le_rfl]
    exact h3.trans_eq (seqGain_congr fun i hi ↦ ((h2 K).1 hω i hi.le).symm)
  · have h2 := hZe (Nat.zero_le K) ω
    rw [ht.zero] at h2
    exact sub_eq_zero.1 h2
  · filter_upwards [hfr, hb, hUb] with ω h2 h3 h4 u hu
    obtain ⟨j, h5⟩ : ∃ j, Z u ω = V u ω + (seqGain (ψ · ω) (fun i ↦ U (t i) ω - V (t i) ω) j +
        ψ j ω * (U u ω - V u ω - (U (t j) ω - V (t j) ω))) := by
      rcases hu.eq_or_lt with rfl | hu
      · refine ⟨K, ?_⟩
        rw [← hZe le_rfl, htK]
        ring
      · have hex : ∃ k, u < t k := ⟨K, hu.trans_eq htK.symm⟩
        obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (n := Nat.find hex) fun h0 ↦ by
          have := Nat.find_spec hex
          rw [h0, ht.zero] at this
          exact not_lt_zero this
        have hju : t j ≤ u := not_lt.1 (Nat.find_min hex (hj ▸ j.lt_succ_self))
        have huj : u < t (j + 1) := by
          have := Nat.find_spec hex
          rwa [hj] at this
        refine ⟨j, ?_⟩
        rw [hZ, Pi.add_apply, Pi.add_apply, gridGain_apply ht.mono ?_ hju huj.le]
        · rfl
        · by_contra! hKj
          exact (hu.trans_eq (ht.eq_of_le j hKj).symm).not_ge hju
    rw [h5]
    have h6 := (h2 j).2
    have h7 := mul_nonneg (hψ1 j ω).1 (h4 u hu)
    have h8 := mul_nonneg (sub_nonneg.2 (hψ1 j ω).2) (h3 u hu)
    linarith
  · refine (measure_mono_ae ?_).trans hGK
    filter_upwards [hfr, hM] with ω h2 h3 ⟨a, ha, b, hb, hab, h4⟩ hω
    obtain ⟨i, hi, rfl⟩ := ht.exists_eq (hF ha) (hE.le N a ha)
    obtain ⟨j, hj, rfl⟩ := ht.exists_eq (hF hb) (hE.le N b hb)
    have hij : i ≤ j := by
      by_contra! hij
      rw [le_antisymm hab (ht.mono hij.le)] at h4
      linarith
    rw [hZe hi, hZe hj] at h4
    have e {k : ℕ} (hk : k ≤ K) : seqGain (ψ · ω) (fun i ↦ U (t i) ω - V (t i) ω) k =
        seqGain (φ · ω) (fun i ↦ U (t i) ω - V (t i) ω) k :=
      seqGain_congr fun i hi ↦ (h2 K).1 hω i (hi.le.trans hk)
    rw [e hi, e hj] at h4
    exact absurd (h3 hω i j hij hj ha hb) (not_le.2 h4)

end Grid

/-! ### Holdings along one path -/

section Path

variable {x : ℕ → ℝ} {α : ℝ}

/-- Hold the excess `x` until it has reached the level `α`. -/
private lemma seqGain_until (hx0 : x 0 = 0) (hα : 0 < α) {φ : ℕ → ℝ}
    (h1 : ∀ i, (∀ j ≤ i, x j < α) → φ i = 1) (h0 : ∀ i, (¬∀ j ≤ i, x j < α) → φ i = 0) :
    (∀ k, 0 ≤ seqGain φ x k - φ k * x k) ∧
      (∀ i j, i ≤ j → x i ≤ x j → seqGain φ x i ≤ seqGain φ x j) ∧
      ∀ K, (∃ k ≤ K, α ≤ x k) → α ≤ seqGain φ x K := by
  have h2 (k : ℕ) : (∀ j ≤ k, x j < α) → seqGain φ x k = x k := by
    induction k with
    | zero => exact fun _ ↦ (Finset.sum_range_zero _).trans hx0.symm
    | succ k ih =>
      intro h
      have h' : ∀ j ≤ k, x j < α := fun j hj ↦ h j (hj.trans k.le_succ)
      rw [seqGain_succ, ih h', h1 k h']
      ring
  have h3 (k : ℕ) : (¬∀ j ≤ k, x j < α) → α ≤ seqGain φ x k := by
    induction k with
    | zero => exact fun h ↦ absurd (fun j hj ↦ by rwa [Nat.le_zero.1 hj, hx0]) h
    | succ k ih =>
      intro h
      by_cases h' : ∀ j ≤ k, x j < α
      · rw [seqGain_succ, h2 k h', h1 k h']
        by_contra! h4
        refine h fun j hj ↦ ?_
        rcases Nat.le_succ_iff.1 hj with hj | rfl
        exacts [h' j hj, by linarith]
      · rw [seqGain_succ, h0 k h', zero_mul, add_zero]
        exact ih h'
  refine ⟨fun k ↦ ?_, fun i j hij hxij ↦ ?_, fun K ⟨k, hk, h⟩ ↦ h3 K fun h' ↦ (h' k hk).not_ge h⟩
  · by_cases h : ∀ j ≤ k, x j < α
    · rw [h2 k h, h1 k h, one_mul, sub_self]
    · rw [h0 k h, zero_mul, sub_zero]
      exact hα.le.trans (h3 k h)
  · by_cases hi : ∀ l ≤ i, x l < α
    · by_cases hj : ∀ l ≤ j, x l < α
      · rwa [h2 i hi, h2 j hj]
      · rw [h2 i hi]
        exact (hi i le_rfl).le.trans (h3 j hj)
    · refine le_of_eq (Nat.le_induction rfl (fun n hn ih ↦ ?_) j hij)
      rw [seqGain_succ, h0 n fun h ↦ hi fun l hl ↦ h l (hl.trans hn), zero_mul, add_zero, ih]

/-- Hold the excess `x` from the first time on at which it is at most `-α`. -/
private lemma seqGain_from (hx0 : x 0 = 0) (hα : 0 < α) {φ : ℕ → ℝ}
    (h1 : ∀ i, (∃ j ≤ i, x j ≤ -α) → φ i = 1) (h0 : ∀ i, (¬∃ j ≤ i, x j ≤ -α) → φ i = 0) :
    (∀ k, 0 ≤ seqGain φ x k - φ k * x k) ∧
      (∀ i j, i ≤ j → x i ≤ x j → 0 ≤ x j → seqGain φ x i ≤ seqGain φ x j) ∧
      ∀ K, 0 ≤ x K → (∃ k ≤ K, x k ≤ -α) → α ≤ seqGain φ x K := by
  have h2 (k : ℕ) : (¬∃ j ≤ k, x j ≤ -α) → seqGain φ x k = 0 := by
    induction k with
    | zero => exact fun _ ↦ Finset.sum_range_zero _
    | succ k ih =>
      intro h
      have h' : ¬∃ j ≤ k, x j ≤ -α := fun ⟨j, hj, hj'⟩ ↦ h ⟨j, hj.trans k.le_succ, hj'⟩
      rw [seqGain_succ, ih h', h0 k h']
      ring
  have h3 (k : ℕ) : (∃ j ≤ k, x j ≤ -α) → x k + α ≤ seqGain φ x k := by
    induction k with
    | zero =>
      rintro ⟨j, hj, h⟩
      rw [Nat.le_zero.1 hj, hx0] at h
      linarith
    | succ k ih =>
      intro h
      by_cases h' : ∃ j ≤ k, x j ≤ -α
      · rw [seqGain_succ, h1 k h']
        linarith [ih h']
      · rw [seqGain_succ, h2 k h', h0 k h']
        obtain ⟨j, hj, h⟩ := h
        rcases Nat.le_succ_iff.1 hj with hj | rfl
        · exact absurd ⟨j, hj, h⟩ h'
        · linarith
  refine ⟨fun k ↦ ?_, fun i j hij hxij hxj ↦ ?_, fun K hK h ↦ by linarith [h3 K h]⟩
  · by_cases h : ∃ j ≤ k, x j ≤ -α
    · rw [h1 k h]
      linarith [h3 k h]
    · rw [h2 k h, h0 k h, zero_mul, sub_zero]
  · by_cases hi : ∃ l ≤ i, x l ≤ -α
    · have h4 : seqGain φ x j - x j = seqGain φ x i - x i := by
        refine Nat.le_induction rfl (fun n hn ih ↦ ?_) j hij
        rw [seqGain_succ, h1 n (let ⟨l, hl, h⟩ := hi; ⟨l, hl.trans hn, h⟩)]
        linarith
      linarith
    · rw [h2 i hi]
      by_cases hj : ∃ l ≤ j, x l ≤ -α
      · linarith [h3 j hj]
      · rw [h2 j hj]

/-- The sum of the squared increments. -/
private def sqSumTo (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, (x (i + 1) - x i) ^ 2

private lemma sqSumTo_mono : Monotone (sqSumTo x) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun _ _ _ ↦ sq_nonneg _

private lemma sqSumTo_nonneg (k : ℕ) : 0 ≤ sqSumTo x k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The holding `(1 - x / 2) / 2` earns a part of the sum of the squared increments. -/
private lemma seqGain_half (hx0 : x 0 = 0) {φ : ℕ → ℝ} (k : ℕ)
    (h : ∀ i < k, φ i = (1 - x i / 2) / 2) :
    seqGain φ x k = x k / 2 - x k ^ 2 / 8 + sqSumTo x k / 8 := by
  induction k with
  | zero => simp [seqGain, sqSumTo, hx0]
  | succ k ih =>
    rw [seqGain_succ, ih fun i hi ↦ h i (hi.trans k.lt_succ_self), h k k.lt_succ_self, sqSumTo,
      sqSumTo, Finset.sum_range_succ]
    ring

private lemma seqGain_mean (hx0 : x 0 = 0) (χ : ℕ → ℝ) (k : ℕ) :
    seqGain (fun i ↦ (1 + χ i) / 2) x k = x k / 2 + seqGain χ x k / 2 := by
  induction k with
  | zero => simp [seqGain, hx0]
  | succ k ih =>
    rw [seqGain_succ, seqGain_succ, ih]
    ring

/-- The running maximum of a sequence and `0`. -/
private def runMax (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (runMax g k) (g (k + 1))

private lemma le_runMax {g : ℕ → ℝ} (h0 : g 0 = 0) (k : ℕ) : g k ≤ runMax g k := by
  cases k with
  | zero => exact h0.le
  | succ k => exact le_max_right _ _

private lemma runMax_mono (g : ℕ → ℝ) : Monotone (runMax g) :=
  monotone_nat_of_le_succ fun _ ↦ le_max_left _ _

/-- The integral from `0` to `w` of the positive part of `1 - v / η`. -/
private noncomputable def bend (η w : ℝ) : ℝ := if w ≤ η then w - w ^ 2 / (2 * η) else η / 2

private lemma bend_nonneg {η w : ℝ} (hη : 0 < η) (hw : 0 ≤ w) : 0 ≤ bend η w := by
  rw [bend]
  split_ifs with h
  · rw [sub_nonneg, div_le_iff₀ (by positivity)]
    nlinarith
  · positivity

private lemma bend_le {η w : ℝ} (hη : 0 < η) : bend η w ≤ η / 2 := by
  rw [bend]
  split_ifs with h
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (w - η)]
  · exact le_rfl

/-- One step of the running maximum `M` of `G`, when `G` grows by `g`. -/
private lemma bend_step {η M G g : ℝ} (hη : 0 < η) (hM : G ≤ M) :
    max M (G + g) - bend η (max M (G + g) - (G + g)) - (M - bend η (M - G)) ≤
      max 0 (1 - (M - G) / η) * g + g ^ 2 / (2 * η) := by
  obtain ⟨w, hw⟩ : ∃ w, w = M - G := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by linarith
  have e1 : max M (G + g) = G + max w g := by
    rw [hw, ← max_add_add_left]
    congr 1
    ring
  rw [e1, ← hw, show G + max w g - (G + g) = max w g - g by ring, show M = G + w by linarith]
  have h2 : (0 : ℝ) < 2 * η := by positivity
  rcases le_total w η with hwη | hwη
  · rw [max_eq_right (sub_nonneg.2 ((div_le_one hη).2 hwη)), bend, bend, ite_eq_left hwη]
    rcases le_total g w with hg | hg
    · rw [max_eq_left hg]
      split_ifs with h
      · refine le_of_eq ?_
        field_simp
        ring
      · rw [← sub_nonneg]
        have e : (1 - w / η) * g + g ^ 2 / (2 * η) -
              (G + w - η / 2 - (G + w - (w - w ^ 2 / (2 * η))))
            = (g + (η - w)) ^ 2 / (2 * η) := by
          field_simp
          ring
        rw [e]
        positivity
    · rw [max_eq_right hg, sub_self, ite_eq_left hη.le, ← sub_nonneg]
      have e : (1 - w / η) * g + g ^ 2 / (2 * η) - (G + g - (0 - 0 ^ 2 / (2 * η)) -
          (G + w - (w - w ^ 2 / (2 * η)))) = (g - w) ^ 2 / (2 * η) := by
        field_simp
        ring
      rw [e]
      positivity
  · rw [max_eq_left (sub_nonpos.2 ((one_le_div hη).2 hwη)), zero_mul, zero_add]
    have hbw : bend η w = η / 2 := by
      rw [bend]
      split_ifs with h
      · rw [le_antisymm h hwη]
        field_simp
        ring
      · rfl
    rw [hbw]
    rcases le_total g w with hg | hg
    · rw [max_eq_left hg, bend]
      split_ifs with h
      · rw [← sub_nonneg]
        have e : g ^ 2 / (2 * η) - (G + w - (w - g - (w - g) ^ 2 / (2 * η)) - (G + w - η / 2)) =
            (g ^ 2 - (η - (w - g)) ^ 2) / (2 * η) := by
          field_simp
          ring
        rw [e]
        refine div_nonneg ?_ h2.le
        nlinarith
      · have : 0 ≤ g ^ 2 / (2 * η) := by positivity
        linarith
    · rw [max_eq_right hg, sub_self, bend, ite_eq_left hη.le, ← sub_nonneg]
      have e : g ^ 2 / (2 * η) - (G + g - (0 - 0 ^ 2 / (2 * η)) - (G + w - η / 2)) =
          (g - η) ^ 2 / (2 * η) + (w - η) := by
        field_simp
        ring
      rw [e]
      have : 0 ≤ (g - η) ^ 2 / (2 * η) := by positivity
      linarith

/-- **Holding a gain only near its running maximum.** The gains `G` of holdings `θ` with `|θ| ≤ 1`
are held with the weight `(1 - (M - G) / η)⁺`, where `M` is their running maximum. The new gain
falls by at most `η` between any two times, and at the end it is at least `M - η`, as long as the
sum of the squared increments of `x` is at most `η²`. -/
private lemma seqGain_nearMax {η : ℝ} (hη : 0 < η) {θ : ℕ → ℝ} (hθ : ∀ i, |θ i| ≤ 1) {K : ℕ}
    (hK : sqSumTo x K ≤ η ^ 2) {ψ : ℕ → ℝ}
    (hψ : ∀ i, ψ i = max 0 (1 - (runMax (seqGain θ x) i - seqGain θ x i) / η)) :
    (∀ i j, i ≤ j → j ≤ K →
      seqGain (fun i ↦ ψ i * θ i) x i ≤ seqGain (fun i ↦ ψ i * θ i) x j + η) ∧
    runMax (seqGain θ x) K ≤ seqGain (fun i ↦ ψ i * θ i) x K + η := by
  set G := seqGain θ x with hG
  set Γ := seqGain (fun i ↦ ψ i * θ i) x with hΓ
  have hG0 : G 0 = 0 := Finset.sum_range_zero _
  set Φ : ℕ → ℝ := fun k ↦ runMax G k - bend η (runMax G k - G k) with hΦ
  have hstep (k : ℕ) : Φ (k + 1) - Φ k ≤ Γ (k + 1) - Γ k +
      (sqSumTo x (k + 1) - sqSumTo x k) / (2 * η) := by
    have h1 := bend_step (g := θ k * (x (k + 1) - x k)) hη (le_runMax hG0 k)
    have e1 : G k + θ k * (x (k + 1) - x k) = G (k + 1) := (seqGain_succ _ _ _).symm
    have e2 : Γ (k + 1) - Γ k = ψ k * (θ k * (x (k + 1) - x k)) := by
      rw [hΓ, seqGain_succ]
      ring
    have e3 : sqSumTo x (k + 1) - sqSumTo x k = (x (k + 1) - x k) ^ 2 := by
      rw [sqSumTo, sqSumTo, Finset.sum_range_succ]
      ring
    rw [e1, ← hψ] at h1
    rw [e2, e3]
    refine h1.trans (add_le_add_right ?_ _)
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).2 (hθ k))
  have hsum (i j : ℕ) (hij : i ≤ j) : Φ j - Φ i ≤ Γ j - Γ i +
      (sqSumTo x j - sqSumTo x i) / (2 * η) := by
    refine Nat.le_induction (by simp) (fun n _ ih ↦ ?_) j hij
    have e : (sqSumTo x (n + 1) - sqSumTo x i) / (2 * η) = (sqSumTo x (n + 1) - sqSumTo x n) /
        (2 * η) + (sqSumTo x n - sqSumTo x i) / (2 * η) := by ring
    rw [e]
    linarith [hstep n]
  have hq (i j : ℕ) (hj : j ≤ K) : (sqSumTo x j - sqSumTo x i) / (2 * η) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := sqSumTo_mono (x := x) hj
    have h2 := sqSumTo_nonneg (x := x) i
    nlinarith
  refine ⟨fun i j hij hj ↦ ?_, ?_⟩
  · have h1 := hsum i j hij
    have h2 := hq i j hj
    have h3 := runMax_mono G hij
    have h4 := bend_le (w := runMax G j - G j) hη
    have h5 := bend_nonneg hη (sub_nonneg.2 (le_runMax hG0 i))
    simp only [hΦ] at h1
    linarith
  · have h1 := hsum 0 K K.zero_le
    have h2 := hq 0 K le_rfl
    have h4 := bend_le (w := runMax G K - G K) hη
    have h5 : Φ 0 = 0 := by simp [hΦ, runMax, hG0, bend, hη.le]
    have h6 : Γ 0 = 0 := Finset.sum_range_zero _
    rw [h5, h6] at h1
    simp only [hΦ] at h1
    linarith

end Path

/-! ### Convergence to a maximal common supermartingale -/

section Convergence

/-- The excess of `U` over `V` at the times of a grid. -/
private abbrev excess (U V : ℝ≥0 → Ω → ℝ) (t : ℕ → ℝ≥0) (ω : Ω) (i : ℕ) : ℝ := U (t i) ω - V (t i) ω

/-- `U` and `V` are nonnegative common supermartingales with one initial value, and `U` increases at
least as much as `V` between the times of `E`. -/
private structure IsAbove (𝓕 : Filtration ℝ≥0 m) (P : Measure Ω) (𝒬 : Set (Measure Ω)) (T : ℝ≥0)
    (V : ℝ≥0 → Ω → ℝ) (E : Finset ℝ≥0) (U : ℝ≥0 → Ω → ℝ) : Prop where
  common : IsCommonSupermartingale 𝓕 𝒬 T U
  adapted : StronglyAdapted 𝓕 U
  zero : U 0 =ᵐ[P] V 0
  nonneg : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ U t ω
  increase : ∀ᵐ ω ∂P, ∀ a ∈ E, ∀ b ∈ E, a ≤ b → V b ω - V a ω ≤ U b ω - U a ω

private lemma ae_excess_zero {E : Finset ℝ≥0} {U : ℝ≥0 → Ω → ℝ} (hU : IsAbove 𝓕 P 𝒬 T V E U)
    {F : Finset ℝ≥0} {t : ℕ → ℝ≥0} {K : ℕ} (ht : IsGrid F T t K) :
    ∀ᵐ ω ∂P, excess U V t ω 0 = 0 := by
  filter_upwards [hU.zero] with ω h
  simp only [excess, ht.zero, h, sub_self]

private lemma ae_excess_le {E : Finset ℝ≥0} {U : ℝ≥0 → Ω → ℝ} (hU : IsAbove 𝓕 P 𝒬 T V E U)
    {t : ℕ → ℝ≥0} (ht : Monotone t) : ∀ᵐ ω ∂P, ∀ i j, i ≤ j → t i ∈ E → t j ∈ E →
      excess U V t ω i ≤ excess U V t ω j := by
  filter_upwards [hU.increase] with ω h i j hij hi hj
  linarith [h _ hi _ hj (ht hij)]

private lemma ae_excess_nonneg {E : Finset ℝ≥0} (hE : 0 ∈ E) {U : ℝ≥0 → Ω → ℝ}
    (hU : IsAbove 𝓕 P 𝒬 T V E U) {F : Finset ℝ≥0} {t : ℕ → ℝ≥0} {K : ℕ} (ht : IsGrid F T t K) :
    ∀ᵐ ω ∂P, ∀ j, t j ∈ E → 0 ≤ excess U V t ω j := by
  filter_upwards [ae_excess_zero hU ht, ae_excess_le hU ht.mono] with ω h1 h2 j hj
  exact h1.symm.trans_le (h2 0 j j.zero_le (ht.zero ▸ hE) hj)

private lemma measurable_excess {E : Finset ℝ≥0} {U : ℝ≥0 → Ω → ℝ} (hU : IsAbove 𝓕 P 𝒬 T V E U)
    (ha : StronglyAdapted 𝓕 V) (t : ℕ → ℝ≥0) (i : ℕ) :
    Measurable[𝓕 (t i)] fun ω ↦ excess U V t ω i :=
  (hU.adapted (t i)).measurable.sub (ha (t i)).measurable

/-- It is known at the time `t i` whether the excess has stayed in `B` at the times up to it. -/
private lemma measurableSet_excess_mem {E : Finset ℝ≥0} {U : ℝ≥0 → Ω → ℝ}
    (hU : IsAbove 𝓕 P 𝒬 T V E U) (ha : StronglyAdapted 𝓕 V) {t : ℕ → ℝ≥0} (ht : Monotone t)
    {B : Set ℝ} (hB : MeasurableSet B) (i : ℕ) :
    MeasurableSet[𝓕 (t i)] {ω | ∀ j ≤ i, excess U V t ω j ∈ B} := by
  simp only [ofPred_forall]
  exact .iInter fun j ↦ .iInter fun hj ↦ 𝓕.mono (ht hj) _ (measurable_excess hU ha t j hB)

variable [IsProbabilityMeasure P] [𝓕.IsComplete P] [𝓕.IsRightContinuous]
  (h𝒬 : ∀ Q ∈ 𝒬, IsEquivProbMeasure P Q) (hne : 𝒬.Nonempty)
  (hV : IsMaximalSupermartingale 𝓕 P 𝒬 T V) (ha : StronglyAdapted 𝓕 V)
  (hr : ∀ ω, IsRightContinuous (V · ω)) (hb : ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ V t ω)
  {E : ℕ → Finset ℝ≥0} (hE : IsTimeExhaustion E T)

include h𝒬 hne hV ha hr hb hE

/-- The excess is small, uniformly over all grids. -/
private lemma IsMaximalSupermartingale.exists_abs_excess_le {α ε : ℝ} (hα : 0 < α) (hε : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ U, IsAbove 𝓕 P 𝒬 T V (E n) U → ∀ (F : Finset ℝ≥0) (t : ℕ → ℝ≥0) (K : ℕ),
      IsGrid F T t K → E n ⊆ F →
        P {ω | ∃ k ≤ K, α ≤ |excess U V t ω k|} ≤ ENNReal.ofReal ε := by
  classical
  set δ := min α (ε / 2) with hδ
  have hδ0 : 0 < δ := lt_min hα (half_pos hε)
  obtain ⟨η, hη, N, h⟩ := hV.exists_measure_seqGain_le h𝒬 hne ha hr hb hE 0 hδ0
  refine ⟨N, fun n hn U hU F t K ht hF ↦ ?_⟩
  have hNF := (hE.mono hn).trans hF
  have hx0 := ae_excess_zero hU ht
  have hxE := ae_excess_le hU ht.mono
  have h0n : 0 ∈ E n := hE.mono n.zero_le hE.zero_mem
  have hxE0 := ae_excess_nonneg h0n hU ht
  have htK : t K ∈ E n := by
    rw [ht.eq_of_le K le_rfl]
    exact hE.mono n.zero_le hE.last_mem
  -- hold the excess until it reaches `α`
  have hup : P {ω | ∃ k ≤ K, α ≤ excess U V t ω k} ≤ ENNReal.ofReal δ := by
    set A : ℕ → Set Ω := fun i ↦ {ω | ∀ j ≤ i, excess U V t ω j < α} with hA
    set φ : ℕ → Ω → ℝ := fun i ↦ (A i).indicator fun _ ↦ 1 with hφ
    have hpath : ∀ᵐ ω ∂P, _ := hx0.mono fun ω hω ↦ seqGain_until (φ := (φ · ω)) hω hα
      (fun i hi ↦ indicator_of_mem (s := A i) hi _) fun i hi ↦ indicator_of_notMem (s := A i) hi _
    refine (measure_mono_ae ?_).trans (h U hU.common hU.zero hU.nonneg F t K ht hNF φ
      (fun i ↦ stronglyMeasurable_const.indicator
        (measurableSet_excess_mem hU ha ht.mono (measurableSet_Iio (a := α)) i))
      (fun i ω ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
        indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩) (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
      antitone_const (.of_forall mem_univ) ?_ ?_ (by simp))
    · filter_upwards [hpath] with ω h1 h2
      exact ⟨mem_univ ω, (min_le_left α _).trans (h1.2.2 K h2)⟩
    · filter_upwards [hpath] with ω h1 k _
      simpa using h1.1 k
    · filter_upwards [hpath, hxE] with ω h1 h2 _ i j hij _ hi hj
      exact (h1.2.1 i j hij (h2 i j hij (hE.mono hn hi) (hE.mono hn hj))).trans
        (le_add_of_nonneg_right hη.le)
  -- hold the excess from the time on at which it reaches `-α`
  have hdown : P {ω | ∃ k ≤ K, excess U V t ω k ≤ -α} ≤ ENNReal.ofReal δ := by
    set A : ℕ → Set Ω := fun i ↦ {ω | ∀ j ≤ i, -α < excess U V t ω j} with hA
    set φ : ℕ → Ω → ℝ := fun i ↦ (A i)ᶜ.indicator fun _ ↦ 1 with hφ
    have hAc (i : ℕ) (ω : Ω) : ω ∈ (A i)ᶜ ↔ ∃ j ≤ i, excess U V t ω j ≤ -α := by
      simp [hA]
    have hpath : ∀ᵐ ω ∂P, _ := hx0.mono fun ω hω ↦ seqGain_from (φ := (φ · ω)) hω hα
      (fun i hi ↦ indicator_of_mem (s := (A i)ᶜ) ((hAc i ω).2 hi) _)
      fun i hi ↦ indicator_of_notMem (s := (A i)ᶜ) (fun h ↦ hi ((hAc i ω).1 h)) _
    refine (measure_mono_ae ?_).trans (h U hU.common hU.zero hU.nonneg F t K ht hNF φ
      (fun i ↦ stronglyMeasurable_const.indicator
        (measurableSet_excess_mem hU ha ht.mono (measurableSet_Ioi (a := -α)) i).compl)
      (fun i ω ↦ ⟨indicator_nonneg (fun _ _ ↦ zero_le_one) ω,
        indicator_le_self' (fun _ _ ↦ zero_le_one) ω⟩) (fun _ ↦ univ) (fun _ ↦ MeasurableSet.univ)
      antitone_const (.of_forall mem_univ) ?_ ?_ (by simp))
    · filter_upwards [hpath, hxE0] with ω h1 h3 h2
      exact ⟨mem_univ ω, (min_le_left α _).trans (h1.2.2 K (h3 K htK) h2)⟩
    · filter_upwards [hpath] with ω h1 k _
      simpa using h1.1 k
    · filter_upwards [hpath, hxE, hxE0] with ω h1 h2 h3 _ i j hij _ hi hj
      exact (h1.2.1 i j hij (h2 i j hij (hE.mono hn hi) (hE.mono hn hj))
        (h3 j (hE.mono hn hj))).trans (le_add_of_nonneg_right hη.le)
  calc P {ω | ∃ k ≤ K, α ≤ |excess U V t ω k|}
      ≤ P ({ω | ∃ k ≤ K, α ≤ excess U V t ω k} ∪ {ω | ∃ k ≤ K, excess U V t ω k ≤ -α}) := by
        refine measure_mono fun ω ⟨k, hk, h1⟩ ↦ ?_
        rcases le_abs.1 h1 with h1 | h1
        exacts [.inl ⟨k, hk, h1⟩, .inr ⟨k, hk, by linarith⟩]
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ :=
        (measure_union_le _ _).trans (add_le_add hup hdown)
    _ ≤ ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hδ0.le hδ0.le]
        exact ENNReal.ofReal_le_ofReal (by linarith [min_le_right α (ε / 2)])

/-- The sums of the squared increments of the excess are small, uniformly over all grids. -/
private lemma IsMaximalSupermartingale.exists_sqSumTo_excess_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ N, ∀ n ≥ N, ∀ U, IsAbove 𝓕 P 𝒬 T V (E n) U → ∀ (F : Finset ℝ≥0) (t : ℕ → ℝ≥0) (K : ℕ),
      IsGrid F T t K → E n ⊆ F →
        P {ω | δ ≤ sqSumTo (excess U V t ω) K} ≤ ENNReal.ofReal δ := by
  classical
  set ε := δ / 8 with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨η, hη, N, h⟩ := hV.exists_measure_seqGain_le h𝒬 hne ha hr hb hE 0 hε0
  obtain ⟨N', h'⟩ := hV.exists_abs_excess_le h𝒬 hne ha hr hb hE one_pos (lt_min hη (half_pos hδ))
  refine ⟨max N N', fun n hn U hU F t K ht hF ↦ ?_⟩
  have hNF := (hE.mono ((le_max_left _ _).trans hn)).trans hF
  have h1 := h' n ((le_max_right _ _).trans hn) U hU F t K ht hF
  have hxm := measurable_excess hU ha t
  have hx0 := ae_excess_zero hU ht
  set G : ℕ → Set Ω := fun i ↦ {ω | ∀ j ≤ i, |excess U V t ω j| < 1} with hG
  have hGa : Antitone G := fun i j hij ω hω l hl ↦ hω l (hl.trans hij)
  set φ : ℕ → Ω → ℝ := fun i ↦ {ω | |excess U V t ω i| < 1}.indicator
    fun ω ↦ (1 - excess U V t ω i / 2) / 2 with hφ
  have hφG {ω : Ω} {k : ℕ} (hω : ω ∈ G k) {i : ℕ} (hi : i ≤ k) :
      φ i ω = (1 - excess U V t ω i / 2) / 2 := indicator_of_mem (hω i hi) _
  have hGK : (G K)ᶜ = {ω | ∃ k ≤ K, 1 ≤ |excess U V t ω k|} := by
    ext ω
    simp [hG]
  rw [← hGK] at h1
  have hB : MeasurableSet {x : ℝ | |x| < 1} := measurableSet_lt continuous_abs.measurable
    measurable_const
  have h2 := h U hU.common hU.zero hU.nonneg F t K ht hNF φ (fun i ↦ ?_) (fun i ω ↦ ?_) G
    (measurableSet_excess_mem hU ha ht.mono hB) hGa ?_ ?_ ?_
    (h1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  · calc P {ω | δ ≤ sqSumTo (excess U V t ω) K}
        ≤ P ({ω | ω ∈ G K ∧ ε ≤ seqGain (φ · ω) (excess U V t ω) K} ∪ (G K)ᶜ) := by
          refine measure_mono_ae ?_
          filter_upwards [hx0, ae_excess_nonneg (hE.mono n.zero_le hE.zero_mem) hU ht]
            with ω h3 h4 (h5 : δ ≤ _)
          by_cases hω : ω ∈ G K
          · refine .inl ⟨hω, ?_⟩
            rw [seqGain_half h3 K fun i hi ↦ hφG hω hi.le]
            have h6 := h4 K (by
              rw [ht.eq_of_le K le_rfl]
              exact hE.mono n.zero_le hE.last_mem)
            have h7 := (abs_lt.1 (hω K le_rfl)).2
            nlinarith
          · exact .inr hω
      _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (δ / 2) := (measure_union_le _ _).trans
          (add_le_add h2 (h1.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
      _ ≤ ENNReal.ofReal δ := by
          rw [← ENNReal.ofReal_add hε0.le (half_pos hδ).le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact (((measurable_const.sub ((hxm i).div_const 2)).div_const 2).indicator
      (hxm i hB)).stronglyMeasurable
  · by_cases hω : |excess U V t ω i| < 1
    · have h3 := abs_lt.1 hω
      simp only [hφ, indicator_of_mem (show ω ∈ {ω | |excess U V t ω i| < 1} from hω)]
      constructor <;> linarith
    · simp only [hφ, indicator_of_notMem (show ω ∉ {ω | |excess U V t ω i| < 1} from hω)]
      exact ⟨le_rfl, zero_le_one⟩
  · filter_upwards [hx0] with ω h3 j hj
    rw [Nat.le_zero.1 hj, h3, abs_zero]
    exact one_pos
  · filter_upwards [hx0] with ω h3 k hω
    rw [seqGain_half h3 k fun i hi ↦ hφG hω hi.le, hφG hω le_rfl]
    have := sqSumTo_nonneg (x := excess U V t ω) k
    change -0 ≤ _ - _ * excess U V t ω k
    nlinarith [sq_nonneg (excess U V t ω k)]
  · filter_upwards [hx0, ae_excess_le hU ht.mono] with ω h3 h4 hω i j hij hj hti htj
    rw [seqGain_half h3 i fun l hl ↦ hφG hω (hl.le.trans (hij.trans hj)),
      seqGain_half h3 j fun l hl ↦ hφG hω (hl.le.trans hj)]
    have h5 := h4 i j hij (hE.mono ((le_max_left _ _).trans hn) hti)
      (hE.mono ((le_max_left _ _).trans hn) htj)
    have h6 := sqSumTo_mono (x := excess U V t ω) hij
    have h7 := abs_lt.1 (hω i (hij.trans hj))
    have h8 := abs_lt.1 (hω j hj)
    nlinarith

/-- **The gains of all holdings between `-1` and `1` in the excess are small**, uniformly over all
grids. -/
private lemma IsMaximalSupermartingale.exists_seqGain_excess_le {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ N, ∀ n ≥ N, ∀ U, IsAbove 𝓕 P 𝒬 T V (E n) U → ∀ (F : Finset ℝ≥0) (t : ℕ → ℝ≥0) (K : ℕ),
      IsGrid F T t K → E n ⊆ F → ∀ θ : ℕ → Ω → ℝ, (∀ i, StronglyMeasurable[𝓕 (t i)] (θ i)) →
        (∀ i ω, |θ i ω| ≤ 1) →
          P {ω | ∃ k ≤ K, ρ ≤ seqGain (θ · ω) (excess U V t ω) k} ≤ ENNReal.ofReal ρ := by
  classical
  have hρ3 : 0 < ρ / 3 := by positivity
  obtain ⟨η₀, hη₀, N₀, h⟩ := hV.exists_measure_seqGain_le h𝒬 hne ha hr hb hE 2 hρ3
  set η := min η₀ (min 1 (ρ / 3)) with hη
  have hη0 : 0 < η := lt_min hη₀ (lt_min one_pos hρ3)
  have hη1 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hη2 : η ≤ ρ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  set κ := min η₀ (ρ / 3) / 2 with hκ
  have hκ0 : 0 < κ := half_pos (lt_min hη₀ hρ3)
  obtain ⟨N₁, h₁⟩ := hV.exists_abs_excess_le h𝒬 hne ha hr hb hE one_pos hκ0
  obtain ⟨N₂, h₂⟩ := hV.exists_sqSumTo_excess_le h𝒬 hne ha hr hb hE
    (lt_min (pow_pos hη0 2) hκ0)
  refine ⟨max N₀ (max N₁ N₂), fun n hn U hU F t K ht hF θ hθ hθ1 ↦ ?_⟩
  have hn0 : N₀ ≤ n := (le_max_left _ _).trans hn
  have hNF := (hE.mono hn0).trans hF
  have h1 := h₁ n ((le_max_left _ _).trans ((le_max_right _ _).trans hn)) U hU F t K ht hF
  have h2 := h₂ n ((le_max_right _ _).trans ((le_max_right _ _).trans hn)) U hU F t K ht hF
  have hxm := measurable_excess hU ha t
  have hxm' {i j : ℕ} (hij : i ≤ j) : Measurable[𝓕 (t j)] fun ω ↦ excess U V t ω i :=
    (hxm i).mono (𝓕.mono (ht.mono hij)) le_rfl
  have hx0 := ae_excess_zero hU ht
  set g : Ω → ℕ → ℝ := fun ω ↦ seqGain (θ · ω) (excess U V t ω) with hg
  have hgm {i j : ℕ} (hij : i ≤ j) : Measurable[𝓕 (t j)] fun ω ↦ g ω i := by
    refine Finset.measurable_fun_sum _ fun l hl ↦ ?_
    have hl' := (Finset.mem_range.1 hl).trans_le hij
    exact ((hθ l).mono (𝓕.mono (ht.mono hl'.le))).measurable.mul ((hxm' hl').sub (hxm' hl'.le))
  have hMm (j : ℕ) {i : ℕ} (hij : i ≤ j) : Measurable[𝓕 (t j)] fun ω ↦ runMax (g ω) i := by
    induction i with
    | zero => exact measurable_const
    | succ i ih => exact (ih (i.le_succ.trans hij)).max (hgm hij)
  have hqm (i : ℕ) : Measurable[𝓕 (t i)] fun ω ↦ sqSumTo (excess U V t ω) i :=
    Finset.measurable_fun_sum _ fun l hl ↦ by
      have hl' := Finset.mem_range.1 hl
      exact ((hxm' hl').sub (hxm' hl'.le)).pow_const 2
  set ψ : ℕ → Ω → ℝ := fun i ω ↦ max 0 (1 - (runMax (g ω) i - g ω i) / η) with hψ
  have hψ1 (i : ℕ) (ω : Ω) : ψ i ω ∈ Icc (0 : ℝ) 1 := by
    refine ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _ (div_nonneg ?_ hη0.le))⟩
    exact sub_nonneg.2 (le_runMax (Finset.sum_range_zero _) i)
  set φ : ℕ → Ω → ℝ := fun i ω ↦ (1 + ψ i ω * θ i ω) / 2 with hφ
  have hφ1 (i : ℕ) (ω : Ω) : φ i ω ∈ Icc (0 : ℝ) 1 := by
    have h3 : |ψ i ω * θ i ω| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg (hψ1 i ω).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hψ1 i ω).2).trans (hθ1 i ω)
    have h4 := abs_le.1 h3
    constructor <;> simp only [hφ] <;> linarith
  set G : ℕ → Set Ω := fun i ↦ {ω | ∀ j ≤ i, |excess U V t ω j| < 1} ∩
    {ω | sqSumTo (excess U V t ω) i ≤ η ^ 2} with hG
  have hB : MeasurableSet {x : ℝ | |x| < 1} := measurableSet_lt continuous_abs.measurable
    measurable_const
  have hGK : P (G K)ᶜ ≤ ENNReal.ofReal (min η₀ (ρ / 3)) := by
    calc P (G K)ᶜ ≤ P ({ω | ∃ k ≤ K, 1 ≤ |excess U V t ω k|} ∪
          {ω | min (η ^ 2) κ ≤ sqSumTo (excess U V t ω) K}) := by
          refine measure_mono fun ω hω ↦ ?_
          rw [hG, mem_compl_iff, mem_inter_iff, not_and_or] at hω
          rcases hω with hω | hω
          · simp only [mem_ofPred_eq, not_forall, not_lt] at hω
            obtain ⟨k, hk, h⟩ := hω
            exact .inl ⟨k, hk, h⟩
          · exact .inr (show min (η ^ 2) κ ≤ _ from (min_le_left _ _).trans (not_le.1 hω).le)
      _ ≤ ENNReal.ofReal κ + ENNReal.ofReal κ := (measure_union_le _ _).trans (add_le_add h1
          (h2.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
      _ = ENNReal.ofReal (min η₀ (ρ / 3)) := by
          rw [← ENNReal.ofReal_add hκ0.le hκ0.le, add_halves]
  have hnear {ω : Ω} {k : ℕ} (hω : ω ∈ G k) := seqGain_nearMax (x := excess U V t ω) hη0
    (θ := (θ · ω)) (hθ1 · ω) hω.2 (ψ := (ψ · ω)) fun _ ↦ rfl
  have h3 := h U hU.common hU.zero hU.nonneg F t K ht hNF φ (fun i ↦ ?_) hφ1 G
    (fun i ↦ (measurableSet_excess_mem hU ha ht.mono hB i).inter
      (measurableSet_le (hqm i) measurable_const)) (fun i j hij ω hω ↦
        ⟨fun l hl ↦ hω.1 l (hl.trans hij), (sqSumTo_mono hij).trans hω.2⟩) ?_ ?_ ?_
    (hGK.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))
  · calc P {ω | ∃ k ≤ K, ρ ≤ g ω k}
        ≤ P ({ω | ω ∈ G K ∧ ρ / 3 ≤ seqGain (φ · ω) (excess U V t ω) K} ∪ (G K)ᶜ) := by
          refine measure_mono_ae ?_
          filter_upwards [hx0, ae_excess_nonneg (hE.mono n.zero_le hE.zero_mem) hU ht]
            with ω h4 h5 ⟨k, hk, h6⟩
          by_cases hω : ω ∈ G K
          · refine .inl ⟨hω, ?_⟩
            rw [seqGain_mean h4]
            have h7 := h5 K (by
              rw [ht.eq_of_le K le_rfl]
              exact hE.mono n.zero_le hE.last_mem)
            have h8 := (hnear hω).2
            have h9 := (h6.trans (le_runMax (g := g ω) (Finset.sum_range_zero _) k)).trans
              (runMax_mono _ hk)
            linarith
          · exact .inr hω
      _ ≤ ENNReal.ofReal (ρ / 3) + ENNReal.ofReal (ρ / 3) := (measure_union_le _ _).trans
          (add_le_add h3 (hGK.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))))
      _ ≤ ENNReal.ofReal ρ := by
          rw [← ENNReal.ofReal_add hρ3.le hρ3.le]
          exact ENNReal.ofReal_le_ofReal (by linarith)
  · exact ((measurable_const.add ((measurable_const.max (measurable_const.sub (((hMm i le_rfl).sub
      (hgm le_rfl)).div_const η))).mul (hθ i).measurable)).div_const 2).stronglyMeasurable
  · filter_upwards [hx0] with ω h4
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · rw [Nat.le_zero.1 hj, h4, abs_zero]
      exact one_pos
    · exact (Finset.sum_range_zero _).trans_le (sq_nonneg η)
  · filter_upwards [hx0] with ω h4 k hω
    rw [seqGain_mean h4]
    have h5 := (hnear hω).1 0 k k.zero_le le_rfl
    have h6 := abs_lt.1 (hω.1 k le_rfl)
    have h7 : φ k ω * excess U V t ω k ≤ 1 :=
      (mul_le_mul_of_nonneg_left h6.2.le (hφ1 k ω).1).trans (by linarith [(hφ1 k ω).2])
    have h8 : seqGain (fun i ↦ ψ i ω * θ i ω) (excess U V t ω) 0 = 0 := Finset.sum_range_zero _
    rw [h8] at h5
    change -2 ≤ _ - φ k ω * excess U V t ω k
    linarith
  · filter_upwards [hx0, ae_excess_le hU ht.mono] with ω h4 h5 hω i j hij hj hti htj
    rw [seqGain_mean h4, seqGain_mean h4]
    have h6 := h5 i j hij (hE.mono hn0 hti) (hE.mono hn0 htj)
    have h7 := (hnear hω).1 i j hij hj
    have h8 : η ≤ η₀ := min_le_left _ _
    linarith

/-- **Convergence to a maximal common supermartingale.** Let `V` be maximal, and let the
nonnegative common supermartingales `U n` with the same initial value increase at least as much as
`V` between the times of the finite sets `E n`, which exhaust a dense set of times. Then `U n → V`
in the semimartingale topology on `[0, T]`. -/
theorem IsMaximalSupermartingale.tendstoEmery {U : ℕ → ℝ≥0 → Ω → ℝ}
    (hU : ∀ n, IsCommonSupermartingale 𝓕 𝒬 T (U n)) (hUa : ∀ n, StronglyAdapted 𝓕 (U n))
    (hUr : ∀ n ω, IsRightContinuous (U n · ω)) (hU0 : ∀ n, U n 0 =ᵐ[P] V 0)
    (hUb : ∀ n, ∀ᵐ ω ∂P, ∀ t ≤ T, 0 ≤ U n t ω)
    (hUE : ∀ n, ∀ᵐ ω ∂P, ∀ a ∈ E n, ∀ b ∈ E n, a ≤ b → V b ω - V a ω ≤ U n b ω - U n a ω) :
    TendstoEmery 𝓕 P (fun n t ↦ U n (min t T)) atTop fun t ↦ V (min t T) := by
  classical
  refine tendstoEmery_of_eventually_le (fun S ε hε ↦ ?_) fun ε hε ↦ .of_forall fun n ↦ ?_
  swap
  · refine le_of_eq_of_le (measure_eq_zero_iff_ae_notMem.2 ?_) zero_le
    filter_upwards [hU0 n] with ω h h1
    have h2 : U n (min 0 T) ω - V (min 0 T) ω = 0 := by rw [min_eq_left zero_le, h, sub_self]
    change ε ≤ ‖U n (min 0 T) ω - V (min 0 T) ω‖ₑ at h1
    rw [h2, eNorm_zero] at h1
    exact hε.not_ge h1
  obtain ⟨q, hq0, hqε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hq0' : (0 : ℝ) < q := by exact_mod_cast hq0
  set ρ : ℝ := q / 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρε : ENNReal.ofReal ρ + ENNReal.ofReal ρ ≤ ε := by
    rw [← ENNReal.ofReal_add hρ0.le hρ0.le, hρ, add_halves, ENNReal.ofReal_coe_nnreal]
    exact hqε.le
  obtain ⟨N, hN⟩ := hV.exists_seqGain_excess_le h𝒬 hne ha hr hb hE hρ0
  filter_upwards [eventually_ge_atTop N] with n hn
  have hA : IsAbove 𝓕 P 𝒬 T V (E n) (U n) := ⟨hU n, hUa n, hU0 n, hUb n, hUE n⟩
  set Y : ℝ≥0 → Ω → ℝ := (fun t ↦ U n (min t T)) - fun t ↦ V (min t T) with hY
  have hYr (ω : Ω) : IsRightContinuous (Y · ω) := by
    have h (X : ℝ≥0 → Ω → ℝ) (hX : IsRightContinuous (X · ω)) :
        IsRightContinuous fun t ↦ X (min t T) ω :=
      hX.comp_of_monotone_of_continuous (fun _ _ h ↦ min_le_min_right T h)
        (continuous_id.min continuous_const)
    exact (h _ (hUr n ω)).sub (h _ (hr ω))
  refine emerySup_le_iff.2 fun W hW ↦ ?_
  have hlt : ENNReal.ofReal ρ < ε :=
    (ENNReal.lt_add_right ENNReal.ofReal_ne_top (ENNReal.ofReal_pos.2 hρ0).ne').trans_le hρε
  refine (measure_mono fun ω hω ↦ hlt.trans_le hω).trans
    ((measure_lt_supUpTo_le (fun ω ↦ isRightContinuous_simpleInt W (hYr ω)) fun D ↦ ?_).trans hρε)
  set F : Finset ℝ≥0 := E n ∪ (endpoints W ∪ D.image (min · T)) with hF
  obtain ⟨t, K, ht⟩ := exists_isGrid F T
  have hWF : endpoints W ⊆ F := Finset.subset_union_left.trans Finset.subset_union_right
  have hθ (i : ℕ) : StronglyMeasurable[𝓕 (t i)] (W (t (i + 1))) := ht.stronglyMeasurable hWF i
  have h1 := hN n hn (U n) hA F t K ht Finset.subset_union_left (fun i ↦ W (t (i + 1))) hθ
    fun i ω ↦ hW _ ω
  have h2 := hN n hn (U n) hA F t K ht Finset.subset_union_left (fun i ω ↦ -W (t (i + 1)) ω)
    (fun i ↦ (hθ i).neg) fun i ω ↦ by rw [abs_neg]; exact hW _ ω
  refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add h1 h2))
  rintro ω ⟨s, hs, -, h3⟩
  obtain ⟨k, hk, hks⟩ := ht.exists_eq (s := min s T) (Finset.mem_union_right _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs))) (min_le_right s T)
  have e : simpleInt W Y s ω = seqGain (fun i ↦ W (t (i + 1)) ω) (excess (U n) V t ω) k := by
    have h4 : simpleInt W Y s ω = simpleInt W (U n - V) (min s T) ω := by
      simp only [simpleInt, simpleIntegral_apply, hY, Pi.sub_apply, min_assoc]
    rw [h4, ← hks, ht.simpleInt_eq hWF]
    rfl
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hρ0.le, e] at h3
  rcases lt_abs.1 h3 with h3 | h3
  · exact .inl ⟨k, hk, h3.le⟩
  · refine .inr ⟨k, hk, h3.le.trans_eq ?_⟩
    simp only [seqGain, neg_mul, Finset.sum_neg_distrib]

end Convergence

end MathFinLib
