import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W6_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W6 : allB S_W6 noCells 0 C_W6 0 (G_W6_0.ds) = true := G_W6_0.ok
theorem len_W6 : (G_W6_0.ds).length = C_W6.length := by simp [G_W6_0.len, C_W6.len]
theorem root_W6 : rootB S_W6 C_W6 = true := by decide +kernel

theorem st_W6 : Delta5.Plan.K5.StD 9 3 [(6, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W6 len_W6 root_W6

#print axioms st_W6
