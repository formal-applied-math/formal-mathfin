import MathFinLib.Models.BlackScholes.Formula

theorem selftest_offtrunk (S K σ T : ℝ) (hS : 0 < S) (hK : 0 < K) :
    MathFinLib.bsCallFormula K 0 σ S T ≤ S := by
  sorry
