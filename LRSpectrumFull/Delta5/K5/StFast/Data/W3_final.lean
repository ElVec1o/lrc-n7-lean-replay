import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.W3_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_W3 : allB S_W3 noCells 0 C_W3 0 (G_W3_0.ds) = true := G_W3_0.ok
theorem len_W3 : (G_W3_0.ds).length = C_W3.length := by simp [G_W3_0.len, C_W3.len]
theorem root_W3 : rootB S_W3 C_W3 = true := by decide +kernel

theorem st_W3 : Delta5.Plan.K5.StD 9 3 [(3, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_W3 len_W3 root_W3

#print axioms st_W3
