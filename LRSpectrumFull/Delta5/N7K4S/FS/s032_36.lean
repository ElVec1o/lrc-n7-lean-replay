import LRSpectrumFull.Delta5.N7K4S.Sem4
import LRSpectrumFull.Delta5.N7K4S.FC.s032_36_0000
import LRSpectrumFull.Delta5.N7K4S.FC.s032_36_0001

/-! semantic module of slice `s032_36` (C route): the .sem theorems from the kernel-checked .chk theorems of the chunk modules, then the root and hit theorems. Made by N7K4_FAST/gen_sem.sh. -/

open CoveringAtInfinity

set_option Elab.async false
n7_chunk_sem4 Delta5.N7K4.Ss032_36 "data/n7k4s/s032_36/sem_0000.txt" 9
n7_chunk_sem4 Delta5.N7K4.Ss032_36 "data/n7k4s/s032_36/sem_0001.txt" 9

namespace Delta5.N7K4

def consSs032_36 : Cons := [(0, 1, 1, 1, [1]), (1, 2, 1, 1, [2, 10]), (2, 3, 1, 1, [3, 11, 19]), (3, 4, 1, 1, [4, 12, 20, 28]), (4, 5, 1, 1, [5, 13, 21, 29, 37]), (5, 6, 1, 1, [6, 14, 22, 30, 38, 46]), (6, 7, 1, 1, [7, 15, 23, 31, 39, 47, 55]), (3, 0, 8, 1, [8, 16, 17, 24, 25, 26]), (0, 4, 1, 32, [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]), (4, 0, 36, 1, [32, 33, 34, 35])]

theorem root_Ss032_36 : regionMat consSs032_36 = Ss032_36.p0.mat :=
  Nat.eq_of_beq_eq_true (by decide +kernel)

theorem hit_Ss032_36 (z : ℕ → ℝ) (hz0 : z 0 = 1) (h0 : 1 ≤ z 1) (h1 : z 1 ≤ z 2) (h2 : z 2 ≤ z 3) (h3 : z 3 ≤ z 4)
    (h4 : z 4 ≤ z 5) (h5 : z 5 ≤ z 6) (h6 : z 6 ≤ z 7) (h8 : z 3 ≤ 8) (hx0 : z 0 * 32 ≤ 1 * z 4) (hx1 : z 4 * 1 ≤ 36 * z 0) :
    Hit 9 z := by
  have hpos : ∀ k, k ≤ 7 → 0 < z k := by
    intro k hk
    interval_cases k <;> linarith
  have hc : ConsOK z consSs032_36 := by
    intro c hc
    simp only [consSs032_36, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith
  have hV := regionMat_valid hc
  rw [root_Ss032_36] at hV
  exact Ss032_36.p0.sem z hz0 hpos hV

end Delta5.N7K4

#print axioms Delta5.N7K4.hit_Ss032_36
