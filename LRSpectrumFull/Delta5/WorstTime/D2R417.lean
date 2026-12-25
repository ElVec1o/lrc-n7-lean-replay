import LRSpectrumFull.Delta5.WorstTime.Run

namespace Delta5.WorstTime.D2R417
open Zone

def pr : Params := { d := 2, D := 17, P := 4, rounds := 1, hn := 152, hd := 221, reg := [⟨0, 1, 1, 1⟩, ⟨1, 0, 17, 5⟩, ⟨1, 2, 1, 1⟩, ⟨2, 1, 24, 5⟩] }

def cert : List ℕ := [1, 0, 0, 1, 4, 0, 2, 1, 0, 1, 2, 2, 0, 1, 0, 0, 0, 0, 1, 0, 1, 2, 3, 1, 2, 2, 0, 2, 1, 1, 0, 1, 1, 0, 1, 0, 1, 5, 1, 2, 1, 1, 0, 1, 6, 0, 1, 0, 1, 4, 1, 1, 2, 1, 0, 1, 3, 0, 1, 0, 0, 0, 1, 2, 0, 1, 0, 1, 2, 1, 1, 2, 1, 0, 1, 1, 0, 1, 0, 0, 2, 2, 1, 2, 2, 0, 1, 0, 1, 3, 0, 1, 0, 1, 6, 0]

theorem pr_ok : pr.Ok := by unfold Params.Ok pr; decide

theorem cert_ok : check pr 1000 cert = true := by decide +kernel

end Delta5.WorstTime.D2R417
