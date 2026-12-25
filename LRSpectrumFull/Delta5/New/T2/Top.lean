/-
  New/T2/Top: `T_2(δ) = ∞` for `δ > 1/4` (PERFECT_A, Theorem 2.4, third line).
  The speeds `(1,2,3)` have no lonely time at any level `δ > 1/4`.
-/
import LRSpectrumFull.Delta5.WorstTime.Basic

open LonelyTime

namespace Delta5.WorstTime.Top

theorem no_lonely_gt_quarter {δ : ℝ} (h : 1 / 4 < δ) (t : ℝ) : ¬ LonelyAt δ ![2, 3] t := by
  rintro ⟨hb, hz⟩
  have h2 := hz 0
  have h3 := hz 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2 h3
  obtain ⟨n, h1a, h1b⟩ := icc_of_good hb
  obtain ⟨k, h2a, h2b⟩ := icc_of_good h2
  obtain ⟨l, h3a, h3b⟩ := icc_of_good h3
  have hk : (k : ℝ) - 2 * n < 2 := by linarith
  have hk' : (k : ℝ) - 2 * n > -1 := by linarith
  have hk1 : k - 2 * n < 2 := by exact_mod_cast hk
  have hk2 : -1 < k - 2 * n := by exact_mod_cast hk'
  have hcases : k - 2 * n = 0 ∨ k - 2 * n = 1 := by omega
  rcases hcases with hp | hp
  · have hpr : (k : ℝ) - 2 * n = 0 := by exact_mod_cast hp
    have q1 : (l : ℝ) - 3 * n < 1 := by linarith
    have q2 : (0 : ℝ) < l - 3 * n := by linarith
    have q1' : l - 3 * n < 1 := by exact_mod_cast q1
    have q2' : 0 < l - 3 * n := by exact_mod_cast q2
    omega
  · have hpr : (k : ℝ) - 2 * n = 1 := by exact_mod_cast hp
    have q1 : (l : ℝ) - 3 * n < 2 := by linarith
    have q2 : (1 : ℝ) < l - 3 * n := by linarith
    have q1' : l - 3 * n < 2 := by exact_mod_cast q1
    have q2' : 1 < l - 3 * n := by exact_mod_cast q2
    omega

/-- For `δ > 1/4` no `c` is an upper bound for the first lonely time of every `z ∈ [1,∞)^2`:
the speeds `(2,3)` have no lonely time at all. -/
theorem not_upperBound_gt_quarter {δ : ℝ} (h : 1 / 4 < δ) (c : ℝ) : ¬ UpperBound 2 δ c := by
  intro hu
  obtain ⟨t, _, _, ht⟩ := hu ![2, 3] (by intro i; fin_cases i <;> simp <;> norm_num)
  exact no_lonely_gt_quarter h t ht

#print axioms no_lonely_gt_quarter
#print axioms not_upperBound_gt_quarter

end Delta5.WorstTime.Top
