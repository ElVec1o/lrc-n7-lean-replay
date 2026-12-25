import LRSpectrumFull.Delta5.WorstTime.RunH
import LRSpectrumFull.Delta5.WorstTime.LoadZ

/-! WOW_3 zone `penc` (d = 4, level 1/6, 2 rounds, horizon 95/66): parameters. -/

namespace Delta5.WorstTime.Penc
open Zone

def pr : Params := { d := 4, D := 6, P := 1, rounds := 2, hn := 95, hd := 66, reg := [⟨0, 1, 1, 1⟩, ⟨1, 0, 47, 5⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 5, 2⟩, ⟨2, 3, 1, 1⟩, ⟨3, 2, 4, 1⟩, ⟨3, 1, 40, 7⟩, ⟨3, 4, 1, 1⟩, ⟨4, 3, 5, 1⟩, ⟨4, 2, 8, 1⟩] }

theorem pr_ok : pr.Ok := by unfold Params.Ok pr; decide

end Delta5.WorstTime.Penc
