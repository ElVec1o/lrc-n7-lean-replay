import LRSpectrumFull.Delta5.K5.StFast.Data.L1a_final
import LRSpectrumFull.Delta5.K5.StFast.Data.L1b_final
import LRSpectrumFull.Delta5.K5.StFast.Data.L1c_final
import LRSpectrumFull.Delta5.K5.StFast.Data.L1d_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W1_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W2_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W3_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W4_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W5_final
import LRSpectrumFull.Delta5.K5.StFast.Data.W6_final
import LRSpectrumFull.Delta5.K5.StFast.Data.Small_final

/-!
# K5.Data.PF16DischSt: the St pins that exist in Lean (LEAN_PF16, 2026-12-26)

* `pins10_proved`   : `Pins10` (the ten four-runner lists), from the ten kernel-verified `st_L1a..d`, `st_W1..6`;
* `st5_small`       : `StD 9 4 [(1,0),(4,1),(5,0)]`, the one five-runner list loaded so far (`st_Small`);
* `st5_of_data`     : the shape in which every other pin is discharged: a fast-loader bundle (`allB`, length, root) gives `StD 9 4 l`.
-/

open RiffordN6D9 RiffordN6D9.Ck Delta5.K5.StFast Delta5.Plan.K5

namespace Delta5.Plan.K5

theorem pins10_proved : Pins10 := by
  apply pins10_of
  intro L hL
  simp only [table, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact st_L1a
  · exact st_L1b
  · exact st_L1c
  · exact st_L1d
  · exact st_W1
  · exact st_W2
  · exact st_W3
  · exact st_W4
  · exact st_W5
  · exact st_W6

theorem st5_small : StD 9 4 [(1, (0 : Int)), (4, (1 : Int)), (5, (0 : Int))] := st_Small pins10_proved

/-- one pin `l` (five runners) from its loaded bundle -/
theorem st5_of_data {l : List (ℕ × ℤ)} {cells : List (List (List Int))} {ds : List (List ℕ)}
    (hok : allB (stList 5 l) noCells 0 cells 0 ds = true) (hlen : ds.length = cells.length)
    (hroot : rootB (stList 5 l) cells = true) : StD 9 4 l :=
  st_of_fast (f := 5) (by decide) (tabOK_five pins10_proved _) hok hlen hroot

end Delta5.Plan.K5

#print axioms Delta5.Plan.K5.pins10_proved
#print axioms Delta5.Plan.K5.st5_small
#print axioms Delta5.Plan.K5.st5_of_data
