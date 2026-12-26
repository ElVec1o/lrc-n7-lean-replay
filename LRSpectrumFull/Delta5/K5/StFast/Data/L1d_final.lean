import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.L1d_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_L1d : allB S_L1d noCells 0 C_L1d 0 (G_L1d_0.ds) = true := G_L1d_0.ok
theorem len_L1d : (G_L1d_0.ds).length = C_L1d.length := by simp [G_L1d_0.len, C_L1d.len]
theorem root_L1d : rootB S_L1d C_L1d = true := by decide +kernel

theorem st_L1d : Delta5.Plan.K5.StD 9 3 [(1, (0 : Int)), (2, (0 : Int)), (3, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_L1d len_L1d root_L1d

#print axioms st_L1d
