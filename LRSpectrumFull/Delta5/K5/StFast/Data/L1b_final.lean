import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.L1b_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_L1b : allB S_L1b noCells 0 C_L1b 0 (G_L1b_0.ds) = true := G_L1b_0.ok
theorem len_L1b : (G_L1b_0.ds).length = C_L1b.length := by simp [G_L1b_0.len, C_L1b.len]
theorem root_L1b : rootB S_L1b C_L1b = true := by decide +kernel

theorem st_L1b : Delta5.Plan.K5.StD 9 3 [(1, (0 : Int)), (3, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_L1b len_L1b root_L1b

#print axioms st_L1b
