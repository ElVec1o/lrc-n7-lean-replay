import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W4_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W4 : allB S_W4 noCells 0 C_W4 0 (G_W4_0.ds) = true := G_W4_0.ok
theorem len_W4 : (G_W4_0.ds).length = C_W4.length := by simp [G_W4_0.len, C_W4.len]
theorem root_W4 : rootB S_W4 C_W4 = true := by decide +kernel

theorem st_W4 : Delta5.Plan.K5.StD 9 3 [(4, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W4 len_W4 root_W4

#print axioms st_W4
