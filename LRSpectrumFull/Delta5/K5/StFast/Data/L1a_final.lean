import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.L1a_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_L1a : allB S_L1a noCells 0 C_L1a 0 (G_L1a_0.ds) = true := G_L1a_0.ok
theorem len_L1a : (G_L1a_0.ds).length = C_L1a.length := by simp [G_L1a_0.len, C_L1a.len]
theorem root_L1a : rootB S_L1a C_L1a = true := by decide +kernel

theorem st_L1a : Delta5.Plan.K5.StD 9 3 [(1, (0 : Int)), (2, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_L1a len_L1a root_L1a

#print axioms st_L1a
