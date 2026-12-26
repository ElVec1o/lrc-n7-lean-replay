import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.L1c_g0

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5


theorem allok_L1c : allB S_L1c noCells 0 C_L1c 0 (G_L1c_0.ds) = true := G_L1c_0.ok
theorem len_L1c : (G_L1c_0.ds).length = C_L1c.length := by simp [G_L1c_0.len, C_L1c.len]
theorem root_L1c : rootB S_L1c C_L1c = true := by decide +kernel

theorem st_L1c : Delta5.Plan.K5.StD 9 3 [(2, (0 : Int)), (3, (0 : Int))] :=
  st_of_fast (f := 4) (by decide) (tabOK_small _ (le_refl _)) allok_L1c len_L1c root_L1c

#print axioms st_L1c
