import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W2_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W2 : allB S_W2 noCells 0 C_W2 0 (G_W2_0.ds) = true := G_W2_0.ok
theorem len_W2 : (G_W2_0.ds).length = C_W2.length := by simp [G_W2_0.len, C_W2.len]
theorem root_W2 : rootB S_W2 C_W2 = true := by decide +kernel

theorem st_W2 : Delta5.Plan.K5.StD 9 3 [(2, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W2 len_W2 root_W2

#print axioms st_W2
