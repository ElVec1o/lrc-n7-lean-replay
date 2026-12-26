import LRSpectrumFull.Delta5.N7K4.FastSem
import LRSpectrumFull.Delta5.N7K4.Load2
import LRSpectrumFull.Delta5.N7K4.ck.s096_128_0000

/-! chunk 1 of slice `s096_128`: pieces 1022..0 (ids descending), 40112 leaves; every `.chk` is accepted by the kernel (`Eq.refl true`). -/

open CoveringAtInfinity

set_option Elab.async false
n7_chunk Delta5.N7K4.Ss096_128 "data/n7k4/s096_128/ck_0001.txt" 9

namespace Delta5.N7K4

def consSs096_128 : Cons := [(0, 1, 1, 1, [1]), (1, 2, 1, 1, [2, 10]), (2, 3, 1, 1, [3, 11, 19]), (3, 4, 1, 1, [4, 12, 20, 28]), (4, 5, 1, 1, [5, 13, 21, 29, 37]), (5, 6, 1, 1, [6, 14, 22, 30, 38, 46]), (6, 7, 1, 1, [7, 15, 23, 31, 39, 47, 55]), (3, 0, 8, 1, [8, 16, 17, 24, 25, 26]), (0, 4, 1, 96, [4, 5, 6, 7, 12, 13, 14, 15, 20, 21, 22, 23, 28, 29, 30, 31]), (4, 0, 128, 1, [32, 33, 34, 35])]

theorem root_Ss096_128 : regionMat consSs096_128 = Ss096_128.p0.mat :=
  Nat.eq_of_beq_eq_true (by decide +kernel)

theorem hit_Ss096_128 (z : ℕ → ℝ) (hz0 : z 0 = 1) (h0 : 1 ≤ z 1) (h1 : z 1 ≤ z 2) (h2 : z 2 ≤ z 3) (h3 : z 3 ≤ z 4)
    (h4 : z 4 ≤ z 5) (h5 : z 5 ≤ z 6) (h6 : z 6 ≤ z 7) (h8 : z 3 ≤ 8) (hx0 : z 0 * 96 ≤ 1 * z 4) (hx1 : z 4 * 1 ≤ 128 * z 0) :
    Hit 9 z := by
  have hpos : ∀ k, k ≤ 7 → 0 < z k := by
    intro k hk
    interval_cases k <;> linarith
  have hc : ConsOK z consSs096_128 := by
    intro c hc
    simp only [consSs096_128, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> linarith
  have hV := regionMat_valid hc
  rw [root_Ss096_128] at hV
  exact Ss096_128.p0.sem z hz0 hpos hV

end Delta5.N7K4
