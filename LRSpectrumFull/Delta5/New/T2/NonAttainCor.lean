/-
  New/T2/NonAttainCor: `T_2(1/4) = 3/4`, `T_3(1/5) = 31/45`, `T_4(1/6) = 95/66` are not attained
  (PERFECT_A, Corollary 3.2).  Uses the project's `worstTime`, `UpperBound` and the three
  equalities `T2.worstTime_two`, `T3.worstTime_three`, `T4Full.worstTime_four`.
-/
import LRSpectrumFull.Delta5.New.T2.NonAttain
import LRSpectrumFull.Delta5.WorstTime.T2
import LRSpectrumFull.Delta5.WorstTime.T3
import LRSpectrumFull.Delta5.WorstTime.T4Full

open LonelyTime

namespace Delta5.WorstTime.NonAttain

/-- General form: an attained worst time with upper bound `c` forces `c ∈ δ + ℕ`. -/
theorem not_attained_of_not_mem {d : ℕ} {δ c : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hub : UpperBound d δ c) (hn : ∀ n : ℕ, c ≠ n + δ) :
    ¬ ∃ z : Speeds d, firstLonely δ z.1 = c := by
  rintro ⟨z, hz⟩
  obtain ⟨n, hn'⟩ := attained_mem hδ0 hδ1 hub z.2 hz
  exact hn n hn'

theorem worstTime_two_not_attained : ¬ ∃ z : Speeds 2, firstLonely (1 / 4) z.1 = worstTime 2 (1 / 4) := by
  rw [T2.worstTime_two]
  refine not_attained_of_not_mem (by norm_num) (by norm_num) T2.upper ?_
  intro n hn
  have h : (2 * n : ℝ) = 1 := by linarith
  have h' : 2 * n = 1 := by exact_mod_cast h
  omega

theorem worstTime_three_not_attained : ¬ ∃ z : Speeds 3, firstLonely (1 / 5) z.1 = worstTime 3 (1 / 5) := by
  rw [T3.worstTime_three]
  refine not_attained_of_not_mem (by norm_num) (by norm_num) T3.upper ?_
  intro n hn
  have h : (45 * n : ℝ) = 22 := by linarith
  have h' : 45 * n = 22 := by exact_mod_cast h
  omega

theorem worstTime_four_not_attained : ¬ ∃ z : Speeds 4, firstLonely (1 / 6) z.1 = worstTime 4 (1 / 6) := by
  rw [T4Full.worstTime_four]
  refine not_attained_of_not_mem (by norm_num) (by norm_num) T4Full.upper ?_
  intro n hn
  have h : (11 * n : ℝ) = 14 := by linarith
  have h' : 11 * n = 14 := by exact_mod_cast h
  omega

#print axioms worstTime_two_not_attained
#print axioms worstTime_three_not_attained
#print axioms worstTime_four_not_attained

end Delta5.WorstTime.NonAttain
