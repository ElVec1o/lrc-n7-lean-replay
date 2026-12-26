import LRSpectrumFull.Delta5.K5.StFast.Glue
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g0
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g1
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g2
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g3
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g4
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_g5

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5

theorem J1 : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds) = true :=
  allB_join S_Small noCells 0 C_Small (G_Small_0.ds) G_Small_1.ds 0 40 40 G_Small_0.ok G_Small_1.ok G_Small_0.len (by omega)
theorem J2 : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds) = true :=
  allB_join S_Small noCells 0 C_Small (G_Small_0.ds ++ G_Small_1.ds) G_Small_2.ds 0 80 80 J1 G_Small_2.ok (by simp [G_Small_0.len, G_Small_1.len]) (by omega)
theorem J3 : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds) = true :=
  allB_join S_Small noCells 0 C_Small (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds) G_Small_3.ds 0 120 120 J2 G_Small_3.ok (by simp [G_Small_0.len, G_Small_1.len, G_Small_2.len]) (by omega)
theorem J4 : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds ++ G_Small_4.ds) = true :=
  allB_join S_Small noCells 0 C_Small (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds) G_Small_4.ds 0 160 160 J3 G_Small_4.ok (by simp [G_Small_0.len, G_Small_1.len, G_Small_2.len, G_Small_3.len]) (by omega)
theorem J5 : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds ++ G_Small_4.ds ++ G_Small_5.ds) = true :=
  allB_join S_Small noCells 0 C_Small (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds ++ G_Small_4.ds) G_Small_5.ds 0 200 200 J4 G_Small_5.ok (by simp [G_Small_0.len, G_Small_1.len, G_Small_2.len, G_Small_3.len, G_Small_4.len]) (by omega)

theorem allok_Small : allB S_Small noCells 0 C_Small 0 (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds ++ G_Small_4.ds ++ G_Small_5.ds) = true := J5
theorem len_Small : (G_Small_0.ds ++ G_Small_1.ds ++ G_Small_2.ds ++ G_Small_3.ds ++ G_Small_4.ds ++ G_Small_5.ds).length = C_Small.length := by simp [G_Small_0.len, G_Small_1.len, G_Small_2.len, G_Small_3.len, G_Small_4.len, G_Small_5.len, C_Small.len]
theorem root_Small : rootB S_Small C_Small = true := by decide +kernel

theorem st_Small (hp : Delta5.Plan.K5.Pins10) : Delta5.Plan.K5.StD 9 4 [(1, (0 : Int)), (4, (1 : Int)), (5, (0 : Int))] :=
  st_of_fast (f := 5) (by decide) (tabOK_five hp _) allok_Small len_Small root_Small

#print axioms st_Small
