import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W5_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W5 : allB S_W5 noCells 0 C_W5 0 (G_W5_0.ds) = true := G_W5_0.ok
theorem len_W5 : (G_W5_0.ds).length = C_W5.length := by simp [G_W5_0.len, C_W5.len]
theorem root_W5 : rootB S_W5 C_W5 = true := by decide +kernel

theorem st_W5 : Delta5.Plan.K5.StD 9 3 [(5, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W5 len_W5 root_W5

#print axioms st_W5
