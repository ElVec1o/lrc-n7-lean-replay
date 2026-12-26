import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W1_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W1 : allB S_W1 noCells 0 C_W1 0 (G_W1_0.ds) = true := G_W1_0.ok
theorem len_W1 : (G_W1_0.ds).length = C_W1.length := by simp [G_W1_0.len, C_W1.len]
theorem root_W1 : rootB S_W1 C_W1 = true := by decide +kernel

theorem st_W1 : Delta5.Plan.K5.StD 9 3 [(1, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W1 len_W1 root_W1

#print axioms st_W1
