import LRSpectrumFull.Delta5.WorstTime.RunH
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-! WOW_3 zone `d4_RB` (d = 4, level 1/6, 2 rounds, horizon 95/66): parameters. -/

namespace Delta5.WorstTime.D4RB
open Zone

def pr : Params := { d := 4, D := 6, P := 1, rounds := 2, hn := 95, hd := 66, reg := [⟨0, 1, 5, 11⟩, ⟨1, 0, 25, 1⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 5, 2⟩, ⟨2, 3, 1, 1⟩, ⟨3, 1, 4, 1⟩, ⟨3, 4, 1, 1⟩, ⟨4, 3, 5, 1⟩] }

theorem pr_ok : pr.Ok := by unfold Params.Ok pr; decide

end Delta5.WorstTime.D4RB
